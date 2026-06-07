extends Node2D

# ─────────────────────────────────────────────────────────────────────────
#  SAIGO – v3 + Online Multiplayer (WebSocket relay, room codes)
#
#  ONLINE FLOW:
#    Home → "ONLINE" button → OnlineLobby screen
#      Host: clicks HOST → gets 4-digit code → waits for guest
#      Guest: enters code → clicks JOIN → waits for host to start
#    Once both connected, host clicks START → game begins (2 players, no AI)
#
#  PROTOCOL (JSON over WebSocket via relay server):
#    create          → server assigns code
#    join {code}     → server connects guest to host
#    guest_joined    → host is notified
#    action {...}    → relayed to peer (all game moves)
#    peer_disconnected → show disconnect overlay
#
#  TURN SYNC:
#    Host  = Player 1 (blue token, bottom)
#    Guest = Player 2 (red token, top)
#    On your turn you act locally, then send the action.
#    On opponent's turn you wait for incoming actions.
# ─────────────────────────────────────────────────────────────────────────

# ── Change this to your deployed server URL ───────────────────────────────
const WS_SERVER = "wss://saigo-server.onrender.com"
# For local testing use:  "ws://localhost:8080"

const SIZE      = 5
const TILE_SIZE = 78
const GAP       = 14
const CORNER_R  = 10.0

# ── online state ──────────────────────────────────────────────────────────
var online_mode    = false
var ws             = WebSocketPeer.new()
var ws_connected   = false
var my_role        = ""        # "host" | "guest"
var room_code      = ""
var online_lobby   : Node2D = null
var ping_timer     = 0.0

# ── game state ────────────────────────────────────────────────────────────
var player_pos           = Vector2i(2, 4)
var peer_pos             = Vector2i(2, 0)   # online opponent
var peer_blocker         = Vector2i(0, 0)

var is_host = false
var my_turn = false
var local_player_id = 1
var ai_positions         = []
var card_used_this_turn = false
var ai_blocker_positions = []
var player_blocker       = Vector2i(4, 4)
var offset               = Vector2.ZERO

var player_node         : Node2D
var player_blocker_node : Node2D
var peer_node           : Node2D   # online opponent token
var peer_blocker_node   : Node2D
var ai_tokens           = []
var ai_blocker_nodes    = []

var tile_nodes  = []
var tile_active = []
var highlighted = []

var token_selected   = false
var blocker_selected = false
var selected_blocker = ""
var has_moved        = false
var blocker_moved    = false
var player_turn      = true
var current_ai       = 0
var card_used        = false
var remove_cards     = 5
var skip_cards       = 1
var teleport_cards   = 1
var ai_remove_cards  = []
var ai_skip_cards    = []
var ai_teleport_cards = []
var active_card      = ""
var game_over        = false
var num_opponents    = 1

var end_turn_btn
var undo_btn
var remove_card_btn
var skip_card_btn
var teleport_card_btn
var turn_label
var timer_label
var ai_card_labels  = []

var history     = []
var home_screen : Node2D
var game_screen : Node2D

var elapsed_time  = 0.0
var timer_running = false

var result_overlay     : Node2D = null
var board_view_overlay : Node2D = null

# ── palette ────────────────────────────────────────────────────────────────
const COL_VELVET_MID  = Color(0.04, 0.26, 0.07)
const COL_VELVET_DARK = Color(0.02, 0.15, 0.04)
const COL_TILE_BASE   = Color(0.70, 0.46, 0.16)
const COL_TILE_HL_P   = Color(0.30, 0.65, 1.00)
const COL_TILE_HL_RM  = Color(0.95, 0.25, 0.25)
const COL_WOOD_PANEL  = Color(0.42, 0.24, 0.07)
const COL_WOOD_DARK   = Color(0.28, 0.14, 0.04)
const COL_PLAYER      = Color(0.22, 0.60, 0.95)
const COL_BLOCKER_COL = Color(0.25, 0.15, 0.05)

const AI_COLORS = [
	Color(0.88, 0.10, 0.10),
	Color(0.08, 0.72, 0.08),
	Color(0.90, 0.55, 0.05),
	Color(0.95, 0.88, 0.05),
]
const AI_START_POS = [
	Vector2i(2, 0), Vector2i(0, 2), Vector2i(4, 2), Vector2i(0, 0),
]
const AI_BLOCKER_START = [
	Vector2i(0, 0), Vector2i(4, 4), Vector2i(0, 4), Vector2i(4, 0),
]

# ── helpers ────────────────────────────────────────────────────────────────
func _tile_center(gp: Vector2i) -> Vector2:
	return Vector2(gp.x * (TILE_SIZE + GAP), gp.y * (TILE_SIZE + GAP)) \
		+ offset + Vector2(TILE_SIZE * 0.5, TILE_SIZE * 0.5)

func _token_pos_from(gp: Vector2i) -> Vector2:
	return _tile_center(gp)

static func _rounded_rect_poly(pos: Vector2, size: Vector2, r: float, steps: int = 8) -> PackedVector2Array:
	var pts = PackedVector2Array()
	var corners = [
		Vector2(pos.x + r,        pos.y + r),
		Vector2(pos.x + size.x - r, pos.y + r),
		Vector2(pos.x + size.x - r, pos.y + size.y - r),
		Vector2(pos.x + r,        pos.y + size.y - r),
	]
	var start_angles = [PI, PI * 1.5, 0.0, PI * 0.5]
	for ci in range(4):
		for si in range(steps + 1):
			var a = start_angles[ci] + (PI * 0.5 / steps) * si
			pts.append(corners[ci] + Vector2(cos(a), sin(a)) * r)
	return pts

# ═════════════════════════════════════════════════════════════════════════
#  WOOD TILE
# ═════════════════════════════════════════════════════════════════════════
class WoodTile extends Node2D:
	var base_color = Color(0.70, 0.46, 0.16)
	var hl_color   = Color(1, 1, 1, 0)
	var grain_seed = 0
	var sz         = Vector2(78, 78)
	var cr         = 10.0

	func _draw():
		var poly = _get_poly(Vector2.ZERO, sz, cr)
		var shadow_poly = _get_poly(Vector2(2, 3), sz, cr)
		draw_colored_polygon(shadow_poly, Color(0, 0, 0, 0.30))
		draw_colored_polygon(poly, base_color)
		var rng = RandomNumberGenerator.new()
		rng.seed = grain_seed
		for _i in range(14):
			var lx  = rng.randf_range(cr, sz.x - cr)
			var off = rng.randf_range(-5.0, 5.0)
			var gc  = Color(base_color.r - 0.13, base_color.g - 0.11, base_color.b - 0.06,
							rng.randf_range(0.35, 0.65))
			draw_line(Vector2(lx, cr * 0.5), Vector2(lx + off, sz.y - cr * 0.5), gc, 1.3)
		draw_line(Vector2(cr, 1), Vector2(sz.x - cr, 1), Color(1, 1, 1, 0.28), 2)
		draw_line(Vector2(1, cr), Vector2(1, sz.y - cr), Color(1, 1, 1, 0.18), 2)
		draw_line(Vector2(cr, sz.y - 1), Vector2(sz.x - cr, sz.y - 1), Color(0, 0, 0, 0.28), 2)
		draw_line(Vector2(sz.x - 1, cr), Vector2(sz.x - 1, sz.y - cr), Color(0, 0, 0, 0.18), 2)
		if hl_color.a > 0.01:
			draw_colored_polygon(poly, hl_color)

	static func _get_poly(pos: Vector2, size: Vector2, r: float) -> PackedVector2Array:
		var pts  = PackedVector2Array()
		var steps = 8
		var corners = [
			Vector2(pos.x + r,          pos.y + r),
			Vector2(pos.x + size.x - r, pos.y + r),
			Vector2(pos.x + size.x - r, pos.y + size.y - r),
			Vector2(pos.x + r,          pos.y + size.y - r),
		]
		var sa = [PI, PI * 1.5, 0.0, PI * 0.5]
		for ci in range(4):
			for si in range(steps + 1):
				var a = sa[ci] + (PI * 0.5 / steps) * si
				pts.append(corners[ci] + Vector2(cos(a), sin(a)) * r)
		return pts

	func set_highlight(col: Color): hl_color = col; queue_redraw()
	func clear_highlight(): hl_color = Color(1, 1, 1, 0); queue_redraw()

# ═════════════════════════════════════════════════════════════════════════
#  ROUND TOKEN
# ═════════════════════════════════════════════════════════════════════════
class RoundToken extends Node2D:
	var col      : Color = Color.WHITE
	var radius   : float = 27.0
	var selected : bool  = false

	func _draw():
		var r = radius
		for s in range(4):
			draw_circle(Vector2(2 + s * 0.5, 3 + s * 0.5), r - s * 0.5, Color(0, 0, 0, 0.10))
		draw_circle(Vector2.ZERO, r, Color(col.r * 0.38, col.g * 0.38, col.b * 0.38, 1.0))
		draw_circle(Vector2.ZERO, r - 2.5, col)
		var dark = Color(col.r * 0.55, col.g * 0.55, col.b * 0.55, 0.55)
		draw_arc(Vector2.ZERO, r - 3, deg_to_rad(20), deg_to_rad(220), 32, dark, 5.0)
		var bright = Color(min(col.r + 0.25, 1.0), min(col.g + 0.25, 1.0), min(col.b + 0.25, 1.0), 0.45)
		draw_circle(Vector2(-r * 0.08, -r * 0.10), r * 0.42, bright)
		draw_circle(Vector2(-r * 0.30, -r * 0.30), r * 0.18, Color(1, 1, 1, 0.70))
		draw_circle(Vector2(-r * 0.34, -r * 0.34), r * 0.09, Color(1, 1, 1, 0.90))
		if selected:
			draw_arc(Vector2.ZERO, r + 5, 0, TAU, 40, Color(1.0, 0.95, 0.1, 0.95), 3.0)
			draw_arc(Vector2.ZERO, r + 8, 0, TAU, 40, Color(1.0, 0.95, 0.1, 0.35), 2.0)

	func set_color(c: Color): col = c; queue_redraw()
	func set_selected(s: bool): selected = s; queue_redraw()

# ═════════════════════════════════════════════════════════════════════════
#  ROUND BLOCKER
# ═════════════════════════════════════════════════════════════════════════
class RoundBlocker extends Node2D:
	var col      : Color = Color(0.25, 0.15, 0.05)
	var half     : float = 19.0
	var cr       : float = 6.0
	var selected : bool  = false

	func _draw():
		var h = half
		var sz = Vector2(h * 2, h * 2)
		var origin = Vector2(-h, -h)
		var shadow = _get_poly(origin + Vector2(2, 3), sz, cr)
		draw_colored_polygon(shadow, Color(0, 0, 0, 0.40))
		var face_col = Color(col.r * 0.45, col.g * 0.45, col.b * 0.45, 1.0)
		var face = _get_poly(origin + Vector2(0, 3), sz, cr)
		draw_colored_polygon(face, face_col)
		var top_poly = _get_poly(origin, sz, cr)
		draw_colored_polygon(top_poly, col)
		var rng = RandomNumberGenerator.new()
		rng.seed = int(col.r * 100 + col.g * 200)
		for _i in range(5):
			var lx = rng.randf_range(-h + cr, h - cr)
			var gc = Color(col.r + 0.08, col.g + 0.06, col.b + 0.03, 0.40)
			draw_line(Vector2(lx, -h + cr), Vector2(lx + rng.randf_range(-3, 3), h - cr), gc, 1.0)
		draw_line(Vector2(-h + cr, -h + 1), Vector2(h - cr, -h + 1), Color(1, 1, 1, 0.22), 2)
		draw_line(Vector2(-h + 1, -h + cr), Vector2(-h + 1, h - cr), Color(1, 1, 1, 0.14), 2)
		draw_circle(Vector2(-h * 0.38, -h * 0.38), h * 0.18, Color(1, 1, 1, 0.28))
		if selected:
			var sel_poly = _get_poly(origin - Vector2(4, 4), sz + Vector2(8, 8), cr + 2)
			draw_polyline(_poly_closed(sel_poly), Color(1.0, 0.9, 0.1, 0.90), 2.5)

	static func _get_poly(pos: Vector2, size: Vector2, r: float) -> PackedVector2Array:
		var pts = PackedVector2Array()
		var steps = 7
		var corners = [
			Vector2(pos.x + r,          pos.y + r),
			Vector2(pos.x + size.x - r, pos.y + r),
			Vector2(pos.x + size.x - r, pos.y + size.y - r),
			Vector2(pos.x + r,          pos.y + size.y - r),
		]
		var sa = [PI, PI * 1.5, 0.0, PI * 0.5]
		for ci in range(4):
			for si in range(steps + 1):
				var a = sa[ci] + (PI * 0.5 / steps) * si
				pts.append(corners[ci] + Vector2(cos(a), sin(a)) * r)
		return pts

	static func _poly_closed(p: PackedVector2Array) -> PackedVector2Array:
		var c = p.duplicate(); c.append(p[0]); return c

	func set_selected(s: bool): selected = s; queue_redraw()

# ═════════════════════════════════════════════════════════════════════════
#  WOOD PANEL
# ═════════════════════════════════════════════════════════════════════════
class WoodPanel extends Node2D:
	var panel_size : Vector2 = Vector2(480, 220)
	var seed_val   : int     = 42
	var base_col   : Color   = Color(0.42, 0.24, 0.07)

	func _draw():
		draw_rect(Rect2(Vector2.ZERO, panel_size), base_col)
		var rng = RandomNumberGenerator.new()
		rng.seed = seed_val
		var plank_h = 28.0
		var y = plank_h
		while y < panel_size.y:
			draw_line(Vector2(0, y), Vector2(panel_size.x, y), Color(0, 0, 0, 0.18), 1.5)
			y += plank_h + rng.randf_range(-4, 8)
		rng.seed = seed_val + 1
		for _pi in range(int(panel_size.y / plank_h) + 2):
			var base_y = _pi * plank_h
			for _gi in range(22):
				var lx    = rng.randf_range(0, panel_size.x)
				var drift = rng.randf_range(-6.0, 6.0)
				var alpha = rng.randf_range(0.08, 0.28)
				var dark  = rng.randf() > 0.5
				var gc    = Color(
					base_col.r + (0.10 if dark else -0.10),
					base_col.g + (0.07 if dark else -0.07),
					base_col.b + (0.03 if dark else -0.03), alpha)
				draw_line(Vector2(lx, base_y + 1), Vector2(lx + drift, base_y + plank_h - 1), gc, 1.1)
		rng.seed = seed_val + 99
		for _ki in range(int(panel_size.x / 90)):
			var kx = rng.randf_range(20, panel_size.x - 20)
			var ky = rng.randf_range(10, panel_size.y - 10)
			var kr = rng.randf_range(4.0, 9.0)
			draw_circle(Vector2(kx, ky), kr,
						Color(base_col.r * 0.60, base_col.g * 0.55, base_col.b * 0.45, 0.55))
			draw_circle(Vector2(kx, ky), kr * 0.5,
						Color(base_col.r * 0.45, base_col.g * 0.40, base_col.b * 0.32, 0.70))
		draw_line(Vector2(0, 0), Vector2(panel_size.x, 0), Color(1, 1, 1, 0.12), 3)
		draw_line(Vector2(0, panel_size.y - 1), Vector2(panel_size.x, panel_size.y - 1), Color(0, 0, 0, 0.30), 3)

# ─────────────────────────────────────────────────────────────────────────
#  LIFECYCLE
# ─────────────────────────────────────────────────────────────────────────
func _ready():
	print("GAME STARTED")
	_build_home()

func _process(delta):
	# Timer
	if timer_running and not game_over:
		elapsed_time += delta
		var mins = int(elapsed_time) / 60
		var secs = int(elapsed_time) % 60
		if timer_label:
			timer_label.text = "Time: %d:%02d" % [mins, secs]

	# WebSocket polling
	if ws_connected or (ws.get_ready_state() != WebSocketPeer.STATE_CLOSED):
		ws.poll()
		var state = ws.get_ready_state()
		if state == WebSocketPeer.STATE_OPEN:
			if not ws_connected:
				ws_connected = true
				_on_ws_open()
			while ws.get_available_packet_count() > 0:
				var raw = ws.get_packet().get_string_from_utf8()
				_on_ws_message(raw)
		elif state == WebSocketPeer.STATE_CLOSED and ws_connected:
			ws_connected = false
			_on_ws_closed()

	# Keep-alive ping every 20s
	if ws_connected:
		ping_timer += delta
		if ping_timer >= 20.0:
			ping_timer = 0.0
			_ws_send({ "type": "ping" })

# ─────────────────────────────────────────────────────────────────────────
#  WEBSOCKET HELPERS
# ─────────────────────────────────────────────────────────────────────────
func _ws_connect():
	ws = WebSocketPeer.new()
	var err = ws.connect_to_url(WS_SERVER)
	if err != OK:
		push_error("WebSocket connect failed: %d" % err)

func _ws_send(obj: Dictionary):
	if ws.get_ready_state() == WebSocketPeer.STATE_OPEN:
		ws.send_text(JSON.stringify(obj))

func _on_ws_open():
	print("WS connected")
	if my_role == "host":
		_ws_send({ "type": "create" })
	else:
		_ws_send({ "type": "join", "code": room_code })

func _on_ws_closed():
	print("WS closed")
	if online_lobby and is_instance_valid(online_lobby):
		_lobby_status("Disconnected from server.")

func _on_ws_message(raw: String):
	var msg = JSON.parse_string(raw)
	if msg == null: return

	match msg.get("type", ""):

		"created":
			room_code = str(msg.code)
			_lobby_status("Your room code: %s\nWaiting for opponent…" % room_code)
			_lobby_set_code_visible(room_code)

		"joined":
			_lobby_status("Joined room %s\nWaiting for host to start…" % room_code)
			_lobby_hide_start()

		"guest_joined":
			_lobby_status("Opponent connected!\nPress START when ready.")
			_lobby_show_start()

		"action":
			_handle_remote_action(msg)

		"peer_disconnected":
			_show_disconnect_overlay()

		"error":
			_lobby_status("Error: %s" % msg.get("reason", "unknown"))

# ─────────────────────────────────────────────────────────────────────────
#  REMOTE ACTION HANDLER
#  All game state is authoritative on the host side.
#  Guest sends actions → host validates, applies, echoes result back.
#  For simplicity both sides keep mirrored state and trust each other
#  (acceptable for a casual game; add server-side validation for competitive).
# ─────────────────────────────────────────────────────────────────────────
func _send_action(d: Dictionary):
	_ws_send(d.merged({ "type": "action" }))

func _handle_remote_action(msg: Dictionary):
	var act = msg.get("act", "")
	match act:

		"start_game":
			# Host tells guest the game has begun
			if my_role == "guest":
				online_lobby.hide()
				_start_online_game()

		"move_token":
			var to = Vector2i(int(msg.x), int(msg.y))
			peer_pos = to
			await _animate_move(peer_node, peer_pos)
			_check_win()

		"move_blocker":
			var to = Vector2i(int(msg.x), int(msg.y))
			var which = str(msg.get("which", "peer"))
			if which == "peer":
				peer_blocker = to
				await _animate_move(peer_blocker_node, peer_blocker)
			else:
				# opponent moved my blocker — only valid if that rule is in play
				player_blocker = to
				await _animate_move(player_blocker_node, player_blocker)

		"remove_tile":
			var tx = int(msg.x); var ty = int(msg.y)
			tile_active[tx][ty] = false
			await _animate_tile_remove(tx, ty)

		"skip_move":
			var to = Vector2i(int(msg.x), int(msg.y))
			var from = peer_pos
			peer_pos = to
			await _animate_skip(peer_node, from, peer_pos)
			_check_win()

		"teleport_move":
			var to = Vector2i(int(msg.x), int(msg.y))
			peer_pos = to
			await _animate_teleport(peer_node, peer_pos)
			_check_win()

		"end_turn":
			# Opponent finished — now it's our turn
			player_turn = true
			card_used   = false
			card_used_this_turn = false
			has_moved   = false
			blocker_moved = false
			active_card = ""
			if turn_label: turn_label.text = "YOUR TURN"
			_update_card_buttons()
			end_turn_btn.disabled = true
			undo_btn.disabled     = true

		"game_over":
			game_over = true
			timer_running = false
			_show_result(str(msg.get("msg", "GAME OVER")))

# ─────────────────────────────────────────────────────────────────────────
#  HOME SCREEN
# ─────────────────────────────────────────────────────────────────────────
func _build_home():
	home_screen = Node2D.new()
	add_child(home_screen)

	var bg = ColorRect.new()
	bg.size  = Vector2(480, 854)
	bg.color = Color(1.0, 0.85, 0.0)
	home_screen.add_child(bg)

	var title = Label.new()
	title.text = "SA!GO"
	title.add_theme_font_size_override("font_size", 90)
	title.add_theme_color_override("font_color", Color(0.2, 0.1, 0.0))
	title.position = Vector2(110, 160)
	home_screen.add_child(title)

	var lbl = Label.new()
	lbl.text = "Choose mode:"
	lbl.add_theme_font_size_override("font_size", 22)
	lbl.add_theme_color_override("font_color", Color(0.2, 0.1, 0.0))
	lbl.position = Vector2(150, 330)
	home_screen.add_child(lbl)

	for cfg in [[1,"2 PLAYERS (vs AI)",380],[2,"3 PLAYERS (vs AI)",460],[3,"4 PLAYERS (vs AI)",540]]:
		var btn = Button.new()
		btn.text = cfg[1]; btn.size = Vector2(300,60); btn.position = Vector2(90,cfg[2])
		btn.add_theme_font_size_override("font_size", 20)
		var n = cfg[0]
		btn.pressed.connect(func(): _start_game(n))
		home_screen.add_child(btn)

	# Online button
	var onl_btn = Button.new()
	onl_btn.text = "🌐  PLAY ONLINE"
	onl_btn.size = Vector2(300, 70)
	onl_btn.position = Vector2(90, 635)
	onl_btn.add_theme_font_size_override("font_size", 22)
	onl_btn.pressed.connect(_on_online_pressed)
	home_screen.add_child(onl_btn)

func _start_game(opponents: int):
	num_opponents = opponents
	online_mode   = false
	home_screen.hide()
	elapsed_time = 0.0; timer_running = true
	_build_game()

# ─────────────────────────────────────────────────────────────────────────
#  ONLINE LOBBY SCREEN
# ─────────────────────────────────────────────────────────────────────────
func _on_online_pressed():
	home_screen.hide()
	_build_lobby()

func _build_lobby():
	online_lobby = Node2D.new()
	add_child(online_lobby)

	var bg = ColorRect.new()
	bg.size=Vector2(480,854); bg.color=Color(0.08,0.08,0.08)
	online_lobby.add_child(bg)

	var title = Label.new(); title.text="SAIGO ONLINE"
	title.add_theme_font_size_override("font_size",30)
	title.add_theme_color_override("font_color",Color(0.95,0.80,0.40))
	title.position=Vector2(120,80); online_lobby.add_child(title)

	# Status label
	var status = Label.new(); status.name="StatusLabel"
	status.text="Choose HOST or JOIN"
	status.add_theme_font_size_override("font_size",16)
	status.add_theme_color_override("font_color",Color.WHITE)
	status.position=Vector2(60,160); status.size=Vector2(360,80)
	status.autowrap_mode=TextServer.AUTOWRAP_WORD_SMART
	online_lobby.add_child(status)

	# Code display (hidden until we have one)
	var code_lbl = Label.new(); code_lbl.name="CodeLabel"
	code_lbl.text=""; code_lbl.visible=false
	code_lbl.add_theme_font_size_override("font_size",52)
	code_lbl.add_theme_color_override("font_color",Color(1.0,0.88,0.0))
	code_lbl.position=Vector2(140,240); online_lobby.add_child(code_lbl)

	# Host button
	var host_btn = Button.new(); host_btn.name="HostBtn"
	host_btn.text="HOST GAME"; host_btn.size=Vector2(300,60); host_btn.position=Vector2(90,320)
	host_btn.add_theme_font_size_override("font_size",20)
	host_btn.pressed.connect(_on_lobby_host); online_lobby.add_child(host_btn)

	# Divider
	var or_lbl = Label.new(); or_lbl.text="─────  or  ─────"
	or_lbl.add_theme_font_size_override("font_size",14)
	or_lbl.add_theme_color_override("font_color",Color(0.6,0.6,0.6))
	or_lbl.position=Vector2(130,395); online_lobby.add_child(or_lbl)

	# Code entry (for guest)
	var code_entry = LineEdit.new(); code_entry.name="CodeEntry"
	code_entry.placeholder_text="Enter room code"
	code_entry.max_length=4
	code_entry.size=Vector2(200,52); code_entry.position=Vector2(140,430)
	code_entry.add_theme_font_size_override("font_size",26)
	code_entry.alignment=HORIZONTAL_ALIGNMENT_CENTER
	online_lobby.add_child(code_entry)

	var join_btn = Button.new(); join_btn.name="JoinBtn"
	join_btn.text="JOIN GAME"; join_btn.size=Vector2(300,60); join_btn.position=Vector2(90,500)
	join_btn.add_theme_font_size_override("font_size",20)
	join_btn.pressed.connect(_on_lobby_join); online_lobby.add_child(join_btn)

	# Start button (host only, hidden until guest joins)
	var start_btn = Button.new(); start_btn.name="StartBtn"
	start_btn.text="START GAME"; start_btn.size=Vector2(300,66); start_btn.position=Vector2(90,590)
	start_btn.add_theme_font_size_override("font_size",22)
	start_btn.visible=false
	start_btn.pressed.connect(_on_lobby_start); online_lobby.add_child(start_btn)

	# Back button
	var back_btn = Button.new(); back_btn.text="← BACK"
	back_btn.size=Vector2(160,44); back_btn.position=Vector2(20,790)
	back_btn.add_theme_font_size_override("font_size",16)
	back_btn.pressed.connect(_on_lobby_back); online_lobby.add_child(back_btn)

func _lobby_status(txt: String):
	if online_lobby and is_instance_valid(online_lobby):
		var lbl = online_lobby.get_node_or_null("StatusLabel")
		if lbl: lbl.text = txt

func _lobby_set_code_visible(code: String):
	if online_lobby and is_instance_valid(online_lobby):
		var lbl = online_lobby.get_node_or_null("CodeLabel")
		if lbl: lbl.text = code; lbl.visible = true

func _lobby_show_start():
	if online_lobby and is_instance_valid(online_lobby):
		var btn = online_lobby.get_node_or_null("StartBtn")
		if btn: btn.visible = true

func _lobby_hide_start():
	if online_lobby and is_instance_valid(online_lobby):
		var btn = online_lobby.get_node_or_null("StartBtn")
		if btn: btn.visible = false

func _on_lobby_host():
	my_role    = "host"
	room_code  = ""
	_lobby_status("Connecting to server…")
	_ws_connect()

func _on_lobby_join():
	if not online_lobby: return
	var entry = online_lobby.get_node_or_null("CodeEntry") as LineEdit
	if entry == null or entry.text.strip_edges() == "":
		_lobby_status("Please enter a room code.")
		return
	my_role   = "guest"
	room_code = entry.text.strip_edges()
	_lobby_status("Connecting to server…")
	_ws_connect()

func _on_lobby_start():
	# Host pressed START
	online_lobby.hide()
	_send_action({ "act": "start_game" })
	_start_online_game()

func _on_lobby_back():
	if ws.get_ready_state() != WebSocketPeer.STATE_CLOSED:
		ws.close()
	ws_connected = false
	online_lobby.queue_free(); online_lobby = null
	home_screen.show()

# ─────────────────────────────────────────────────────────────────────────
#  START ONLINE GAME
# ─────────────────────────────────────────────────────────────────────────
func _start_online_game():
	online_mode   = true
	num_opponents = 1   # always 1 human opponent online

	# Host is blue (bottom), Guest is red (top)
	# Host goes first (player_turn=true for host, false for guest)
	if my_role == "host":
		player_pos     = Vector2i(2, 4)
		player_blocker = Vector2i(4, 4)
		peer_pos       = Vector2i(2, 0)
		peer_blocker   = Vector2i(0, 0)
		player_turn    = true
	else:
		player_pos     = Vector2i(2, 0)
		player_blocker = Vector2i(0, 0)
		peer_pos       = Vector2i(2, 4)
		peer_blocker   = Vector2i(4, 4)
		player_turn    = false

	elapsed_time = 0.0; timer_running = true
	_build_online_game()

# ─────────────────────────────────────────────────────────────────────────
#  BUILD ONLINE GAME BOARD
# ─────────────────────────────────────────────────────────────────────────
func _build_online_game():
	# Reuse most of _build_game() logic but without AI setup
	game_screen = Node2D.new()
	add_child(game_screen)

	ai_positions.clear(); ai_blocker_positions.clear()
	ai_tokens.clear(); ai_blocker_nodes.clear()
	ai_remove_cards.clear(); ai_skip_cards.clear(); ai_teleport_cards.clear()
	ai_card_labels.clear(); tile_nodes.clear(); tile_active.clear()
	highlighted.clear(); history.clear()
	token_selected=false; blocker_selected=false; has_moved=false
	blocker_moved=false; card_used=false; active_card=""; game_over=false
	result_overlay=null; board_view_overlay=null
	remove_cards=5; skip_cards=1; teleport_cards=1

	var total   = SIZE * (TILE_SIZE + GAP) - GAP
	var board_w = total + 40
	var board_x = (480 - board_w) / 2.0
	var board_top = 180
	var board_h = total + 40
	offset = Vector2(board_x + 20, board_top + 20)

	var bg = ColorRect.new()
	bg.size = Vector2(480,854); bg.color = Color(0.09,0.09,0.09)
	game_screen.add_child(bg)

	var top_wp = WoodPanel.new()
	top_wp.panel_size = Vector2(480, board_top); top_wp.seed_val=7; top_wp.base_col=COL_WOOD_PANEL
	game_screen.add_child(top_wp)

	var top_strip = ColorRect.new()
	top_strip.size=Vector2(480,4); top_strip.position=Vector2(0,board_top-4)
	top_strip.color=COL_WOOD_DARK; game_screen.add_child(top_strip)

	var title_lbl = Label.new(); title_lbl.text="SAIGO ONLINE"
	title_lbl.add_theme_font_size_override("font_size",20)
	title_lbl.add_theme_color_override("font_color",Color(0.95,0.80,0.40))
	title_lbl.position=Vector2(150,6); game_screen.add_child(title_lbl)

	# Role indicator
	var role_col  = COL_PLAYER if my_role=="host" else AI_COLORS[0]
	var role_name = "HOST (Blue)" if my_role=="host" else "GUEST (Red)"
	var role_lbl  = Label.new(); role_lbl.text="You: %s" % role_name
	role_lbl.add_theme_font_size_override("font_size",13)
	role_lbl.add_theme_color_override("font_color",role_col)
	role_lbl.position=Vector2(20,32); game_screen.add_child(role_lbl)

	# Room code label
	var rc_lbl = Label.new(); rc_lbl.text="Room: %s" % room_code
	rc_lbl.add_theme_font_size_override("font_size",13)
	rc_lbl.add_theme_color_override("font_color",Color(0.7,0.7,0.7))
	rc_lbl.position=Vector2(320,32); game_screen.add_child(rc_lbl)

	turn_label = Label.new()
	turn_label.text = "YOUR TURN" if player_turn else "OPPONENT'S TURN"
	turn_label.add_theme_font_size_override("font_size",16)
	turn_label.add_theme_color_override("font_color",Color.WHITE)
	turn_label.position=Vector2(155,56); game_screen.add_child(turn_label)

	timer_label = Label.new(); timer_label.text="Time: 0:00"
	timer_label.add_theme_font_size_override("font_size",13)
	timer_label.add_theme_color_override("font_color",Color(0.9,0.9,0.9))
	timer_label.position=Vector2(190,100); game_screen.add_child(timer_label)

	# Opponent card counts (read-only display)
	var opp_col = AI_COLORS[0] if my_role=="host" else COL_PLAYER
	var opp_lbl = Label.new(); opp_lbl.text="Opponent:"
	opp_lbl.add_theme_font_size_override("font_size",11)
	opp_lbl.add_theme_color_override("font_color",opp_col)
	opp_lbl.position=Vector2(20,130); game_screen.add_child(opp_lbl)

	# Board background
	var board_bg = ColorRect.new()
	board_bg.size=Vector2(board_w,board_h); board_bg.position=Vector2(board_x,board_top)
	board_bg.color=COL_VELVET_DARK; game_screen.add_child(board_bg)

	var felt = ColorRect.new()
	felt.size=Vector2(board_w-12,board_h-12); felt.position=Vector2(board_x+6,board_top+6)
	felt.color=COL_VELVET_MID; game_screen.add_child(felt)

	# Tiles
	for x in range(SIZE):
		tile_nodes.append([]); tile_active.append([])
		for y in range(SIZE):
			var tile = WoodTile.new()
			tile.sz=Vector2(TILE_SIZE,TILE_SIZE); tile.cr=CORNER_R
			tile.position=Vector2(x*(TILE_SIZE+GAP),y*(TILE_SIZE+GAP))+offset
			tile.grain_seed=x*137+y*31+11; tile.base_color=COL_TILE_BASE
			game_screen.add_child(tile)
			tile_nodes[x].append(tile); tile_active[x].append(true)

	# Bottom panel
	var bottom_y = board_top + board_h
	var bot_wp = WoodPanel.new()
	bot_wp.panel_size=Vector2(480,854-bottom_y); bot_wp.position=Vector2(0,bottom_y)
	bot_wp.seed_val=33; bot_wp.base_col=COL_WOOD_PANEL; game_screen.add_child(bot_wp)
	var bot_strip = ColorRect.new()
	bot_strip.size=Vector2(480,4); bot_strip.position=Vector2(0,bottom_y)
	bot_strip.color=COL_WOOD_DARK; game_screen.add_child(bot_strip)

	# My token & blocker
	var my_col = COL_PLAYER if my_role=="host" else AI_COLORS[0]
	player_node = RoundToken.new(); (player_node as RoundToken).col=my_col
	game_screen.add_child(player_node)
	player_blocker_node = RoundBlocker.new(); game_screen.add_child(player_blocker_node)

	# Peer token & blocker
	var peer_col = AI_COLORS[0] if my_role=="host" else COL_PLAYER
	peer_node = RoundToken.new(); (peer_node as RoundToken).col=peer_col
	game_screen.add_child(peer_node)
	peer_blocker_node = RoundBlocker.new(); game_screen.add_child(peer_blocker_node)

	# Card buttons
	var card_y = bottom_y + 12
	remove_card_btn   = _make_card_btn("✕\nx%d" % remove_cards,   Vector2(60,65), Vector2(80,  card_y))
	skip_card_btn     = _make_card_btn("↷\nx%d" % skip_cards,     Vector2(60,65), Vector2(200, card_y))
	teleport_card_btn = _make_card_btn("✦\nx%d" % teleport_cards, Vector2(60,65), Vector2(320, card_y))
	remove_card_btn.pressed.connect(_on_remove_card)
	skip_card_btn.pressed.connect(_on_skip_card)
	teleport_card_btn.pressed.connect(_on_teleport_card)
	game_screen.add_child(remove_card_btn)
	game_screen.add_child(skip_card_btn)
	game_screen.add_child(teleport_card_btn)

	var btn_y = card_y + 75
	undo_btn=Button.new(); undo_btn.text="UNDO"
	undo_btn.size=Vector2(130,46); undo_btn.position=Vector2(50,btn_y)
	undo_btn.disabled=true; undo_btn.pressed.connect(_on_undo)
	game_screen.add_child(undo_btn)

	end_turn_btn=Button.new(); end_turn_btn.text="END TURN"
	end_turn_btn.size=Vector2(150,46); end_turn_btn.position=Vector2(250,btn_y)
	end_turn_btn.disabled=true; end_turn_btn.pressed.connect(_on_end_turn)
	game_screen.add_child(end_turn_btn)

	var exit_btn=Button.new(); exit_btn.text="X"
	exit_btn.size=Vector2(44,44); exit_btn.position=Vector2(424,6)
	exit_btn.add_theme_font_size_override("font_size",18)
	exit_btn.pressed.connect(_on_exit_pressed)
	game_screen.add_child(exit_btn)

	_update_positions_online()
	_update_card_buttons()

func _update_positions_online():
	player_node.position         = _token_pos_from(player_pos)
	player_blocker_node.position = _token_pos_from(player_blocker)
	peer_node.position           = _token_pos_from(peer_pos)
	peer_blocker_node.position   = _token_pos_from(peer_blocker)

# ─────────────────────────────────────────────────────────────────────────
#  GAME BUILD  (vs AI, unchanged)
# ─────────────────────────────────────────────────────────────────────────
func _build_game():
	game_screen = Node2D.new()
	add_child(game_screen)

	player_pos=Vector2i(2,4); player_blocker=Vector2i(4,4)
	ai_positions.clear(); ai_blocker_positions.clear()
	ai_tokens.clear(); ai_blocker_nodes.clear()
	ai_remove_cards.clear(); ai_skip_cards.clear(); ai_teleport_cards.clear()
	ai_card_labels.clear(); tile_nodes.clear(); tile_active.clear()
	highlighted.clear(); history.clear()
	token_selected=false; blocker_selected=false; has_moved=false
	blocker_moved=false; player_turn=true; current_ai=0; card_used=false
	remove_cards=5; skip_cards=1; teleport_cards=1; active_card=""; game_over=false
	result_overlay=null; board_view_overlay=null

	for i in range(num_opponents):
		ai_positions.append(AI_START_POS[i])
		ai_blocker_positions.append(AI_BLOCKER_START[i])
		ai_remove_cards.append(5); ai_skip_cards.append(1); ai_teleport_cards.append(1)

	var total   = SIZE*(TILE_SIZE+GAP)-GAP
	var board_w = total+40; var board_x=(480-board_w)/2.0
	var board_top=222; var board_h=total+40
	offset=Vector2(board_x+20,board_top+20)

	var bg=ColorRect.new(); bg.size=Vector2(480,854); bg.color=Color(0.09,0.09,0.09)
	game_screen.add_child(bg)
	var top_wp=WoodPanel.new(); top_wp.panel_size=Vector2(480,board_top)
	top_wp.seed_val=7; top_wp.base_col=COL_WOOD_PANEL; game_screen.add_child(top_wp)
	var top_strip=ColorRect.new(); top_strip.size=Vector2(480,4)
	top_strip.position=Vector2(0,board_top-4); top_strip.color=COL_WOOD_DARK; game_screen.add_child(top_strip)
	var title_lbl=Label.new(); title_lbl.text="SAIGO"
	title_lbl.add_theme_font_size_override("font_size",28)
	title_lbl.add_theme_color_override("font_color",Color(0.95,0.80,0.40))
	title_lbl.position=Vector2(185,6); game_screen.add_child(title_lbl)
	turn_label=Label.new(); turn_label.text="YOUR TURN"
	turn_label.add_theme_font_size_override("font_size",16)
	turn_label.add_theme_color_override("font_color",Color.WHITE)
	turn_label.position=Vector2(175,38); game_screen.add_child(turn_label)
	timer_label=Label.new(); timer_label.text="Time: 0:00"
	timer_label.add_theme_font_size_override("font_size",13)
	timer_label.add_theme_color_override("font_color",Color(0.9,0.9,0.9))
	timer_label.position=Vector2(190,60); game_screen.add_child(timer_label)
	for i in range(num_opponents):
		var col=AI_COLORS[i]; var row_y=82+i*36
		var opp_lbl=Label.new(); opp_lbl.text="Opp %d:" % (i+1)
		opp_lbl.add_theme_font_size_override("font_size",11)
		opp_lbl.add_theme_color_override("font_color",col)
		opp_lbl.position=Vector2(20,row_y); game_screen.add_child(opp_lbl)
		var rm_lbl=_make_card_label("✕x%d" % ai_remove_cards[i],col)
		rm_lbl.position=Vector2(90,row_y); game_screen.add_child(rm_lbl)
		var sk_lbl=_make_card_label("↷x%d" % ai_skip_cards[i],col)
		sk_lbl.position=Vector2(170,row_y); game_screen.add_child(sk_lbl)
		var tl_lbl=_make_card_label("✦x%d" % ai_teleport_cards[i],col)
		tl_lbl.position=Vector2(240,row_y); game_screen.add_child(tl_lbl)
		ai_card_labels.append([rm_lbl,sk_lbl,tl_lbl])
	var board_bg=ColorRect.new(); board_bg.size=Vector2(board_w,board_h)
	board_bg.position=Vector2(board_x,board_top); board_bg.color=COL_VELVET_DARK
	game_screen.add_child(board_bg)
	var felt=ColorRect.new(); felt.size=Vector2(board_w-12,board_h-12)
	felt.position=Vector2(board_x+6,board_top+6); felt.color=COL_VELVET_MID
	game_screen.add_child(felt)
	for x in range(SIZE):
		tile_nodes.append([]); tile_active.append([])
		for y in range(SIZE):
			var tile=WoodTile.new(); tile.sz=Vector2(TILE_SIZE,TILE_SIZE); tile.cr=CORNER_R
			tile.position=Vector2(x*(TILE_SIZE+GAP),y*(TILE_SIZE+GAP))+offset
			tile.grain_seed=x*137+y*31+11; tile.base_color=COL_TILE_BASE
			game_screen.add_child(tile); tile_nodes[x].append(tile); tile_active[x].append(true)
	var bottom_y=board_top+board_h
	var bot_wp=WoodPanel.new(); bot_wp.panel_size=Vector2(480,854-bottom_y)
	bot_wp.position=Vector2(0,bottom_y); bot_wp.seed_val=33; bot_wp.base_col=COL_WOOD_PANEL
	game_screen.add_child(bot_wp)
	var bot_strip=ColorRect.new(); bot_strip.size=Vector2(480,4)
	bot_strip.position=Vector2(0,bottom_y); bot_strip.color=COL_WOOD_DARK; game_screen.add_child(bot_strip)
	player_node=RoundToken.new(); (player_node as RoundToken).col=COL_PLAYER
	game_screen.add_child(player_node)
	player_blocker_node=RoundBlocker.new(); game_screen.add_child(player_blocker_node)
	for i in range(num_opponents):
		var tok=RoundToken.new(); (tok as RoundToken).col=AI_COLORS[i]
		game_screen.add_child(tok); ai_tokens.append(tok)
		var blk=RoundBlocker.new(); game_screen.add_child(blk); ai_blocker_nodes.append(blk)
	var card_y=bottom_y+12
	remove_card_btn=_make_card_btn("✕\nx%d" % remove_cards,Vector2(60,65),Vector2(80,card_y))
	skip_card_btn=_make_card_btn("↷\nx%d" % skip_cards,Vector2(60,65),Vector2(200,card_y))
	teleport_card_btn=_make_card_btn("✦\nx%d" % teleport_cards,Vector2(60,65),Vector2(320,card_y))
	remove_card_btn.pressed.connect(_on_remove_card)
	skip_card_btn.pressed.connect(_on_skip_card)
	teleport_card_btn.pressed.connect(_on_teleport_card)
	game_screen.add_child(remove_card_btn); game_screen.add_child(skip_card_btn)
	game_screen.add_child(teleport_card_btn)
	var btn_y=card_y+75
	undo_btn=Button.new(); undo_btn.text="UNDO"
	undo_btn.size=Vector2(130,46); undo_btn.position=Vector2(50,btn_y)
	undo_btn.disabled=true; undo_btn.pressed.connect(_on_undo); game_screen.add_child(undo_btn)
	end_turn_btn=Button.new(); end_turn_btn.text="END TURN"
	end_turn_btn.size=Vector2(150,46); end_turn_btn.position=Vector2(250,btn_y)
	end_turn_btn.disabled=true; end_turn_btn.pressed.connect(_on_end_turn); game_screen.add_child(end_turn_btn)
	var exit_btn=Button.new(); exit_btn.text="X"
	exit_btn.size=Vector2(44,44); exit_btn.position=Vector2(424,6)
	exit_btn.add_theme_font_size_override("font_size",18)
	exit_btn.pressed.connect(_on_exit_pressed); game_screen.add_child(exit_btn)
	_update_positions()

func _make_card_btn(txt:String,sz:Vector2,pos:Vector2)->Button:
	var btn=Button.new(); btn.text=txt; btn.size=sz; btn.position=pos
	btn.add_theme_font_size_override("font_size",14); return btn

func _make_card_label(txt:String,col:Color)->Label:
	var lbl=Label.new(); lbl.text=txt
	lbl.add_theme_font_size_override("font_size",12)
	lbl.add_theme_color_override("font_color",col); return lbl

# ─────────────────────────────────────────────────────────────────────────
#  ANIMATIONS
# ─────────────────────────────────────────────────────────────────────────
func _animate_move(node:Node2D,to_gp:Vector2i)->void:
	var tw=create_tween(); tw.set_ease(Tween.EASE_OUT).set_trans(Tween.TRANS_CUBIC)
	tw.tween_property(node,"position",_token_pos_from(to_gp),0.22); await tw.finished

func _animate_tile_remove(x:int,y:int)->void:
	var tile=tile_nodes[x][y] as WoodTile
	for _f in range(2):
		tile.set_highlight(Color(1,0.1,0.1,0.72))
		await get_tree().create_timer(0.11).timeout
		tile.set_highlight(Color(1,0.1,0.1,0.0))
		await get_tree().create_timer(0.07).timeout
	var tw=create_tween(); tw.set_parallel(true)
	tw.tween_property(tile,"scale",Vector2(0.04,0.04),0.24)
	tw.tween_property(tile,"modulate:a",0.0,0.24)
	await tw.finished; tile.hide(); tile.scale=Vector2.ONE; tile.modulate=Color.WHITE

func _animate_skip(node:Node2D,from_gp:Vector2i,to_gp:Vector2i)->void:
	var ghost:Node2D
	if node is RoundToken:
		ghost=RoundToken.new(); (ghost as RoundToken).col=(node as RoundToken).col
	else: ghost=RoundBlocker.new()
	game_screen.add_child(ghost); ghost.position=_token_pos_from(from_gp)
	ghost.modulate=Color(1,1,1,0.50)
	var gt=create_tween(); gt.tween_property(ghost,"modulate:a",0.0,0.38)
	await _animate_move(node,to_gp)
	await get_tree().create_timer(0.18).timeout; ghost.queue_free()

func _animate_teleport(node:Node2D,to_gp:Vector2i)->void:
	var tout=create_tween(); tout.tween_property(node,"modulate:a",0.0,0.16)
	await tout.finished; node.position=_token_pos_from(to_gp)
	var tin=create_tween(); tin.tween_property(node,"modulate:a",1.0,0.20); await tin.finished

# ─────────────────────────────────────────────────────────────────────────
#  POSITION UPDATE
# ─────────────────────────────────────────────────────────────────────────
func _update_positions():
	player_node.position=_token_pos_from(player_pos)
	player_blocker_node.position=_token_pos_from(player_blocker)
	for i in range(num_opponents):
		ai_tokens[i].position=_token_pos_from(ai_positions[i])
		ai_blocker_nodes[i].position=_token_pos_from(ai_blocker_positions[i])

# ─────────────────────────────────────────────────────────────────────────
#  HIGHLIGHT HELPERS
# ─────────────────────────────────────────────────────────────────────────
func _clear_highlights():
	for x in range(SIZE):
		for y in range(SIZE):
			if tile_active[x][y]: (tile_nodes[x][y] as WoodTile).clear_highlight()

func _highlight_cells(cells:Array,col:Color):
	highlighted.clear()
	for c in cells:
		(tile_nodes[c.x][c.y] as WoodTile).set_highlight(Color(col.r,col.g,col.b,0.55))
		highlighted.append(c)

func _highlight_outer(col:Color):
	for x in range(SIZE):
		for y in range(SIZE):
			if not tile_active[x][y]: continue
			if _is_outer(x,y) and not _is_occupied_online(Vector2i(x,y)):
				(tile_nodes[x][y] as WoodTile).set_highlight(Color(col.r,col.g,col.b,0.55))

func _highlight_adjacent(pos:Vector2i,col:Color):
	_clear_highlights(); highlighted.clear()
	for d in [Vector2i(0,-1),Vector2i(1,0),Vector2i(-1,0),Vector2i(0,1)]:
		var np=pos+d
		if np.x>=0 and np.x<SIZE and np.y>=0 and np.y<SIZE:
			if tile_active[np.x][np.y] and not _is_occupied_full(np):
				(tile_nodes[np.x][np.y] as WoodTile).set_highlight(Color(col.r,col.g,col.b,0.55))
				highlighted.append(np)

func _highlight_teleport_tiles(col:Color):
	highlighted.clear()
	for x in range(SIZE):
		for y in range(SIZE):
			if tile_active[x][y] and not _is_occupied_full(Vector2i(x,y)):
				(tile_nodes[x][y] as WoodTile).set_highlight(Color(col.r,col.g,col.b,0.55))
				highlighted.append(Vector2i(x,y))

# ─────────────────────────────────────────────────────────────────────────
#  LOGIC HELPERS
# ─────────────────────────────────────────────────────────────────────────
func _is_outer(x:int,y:int)->bool:
	if not tile_active[x][y]: return false
	for d in [Vector2i(0,-1),Vector2i(1,0),Vector2i(-1,0),Vector2i(0,1)]:
		var nx=x+d.x; var ny=y+d.y
		if nx<0 or nx>=SIZE or ny<0 or ny>=SIZE: return true
		if not tile_active[nx][ny]: return true
	return false

# Used for vs-AI mode
func _is_occupied(pos:Vector2i)->bool:
	if pos==player_pos or pos==player_blocker: return true
	for i in range(num_opponents):
		if pos==ai_positions[i] or pos==ai_blocker_positions[i]: return true
	return false

# Used for online mode
func _is_occupied_online(pos:Vector2i)->bool:
	return pos==player_pos or pos==player_blocker or pos==peer_pos or pos==peer_blocker

func _is_occupied_full(pos:Vector2i)->bool:
	if online_mode: return _is_occupied_online(pos)
	return _is_occupied(pos)

func _get_valid_moves(pos:Vector2i)->Array:
	var moves=[]
	for d in [Vector2i(0,-1),Vector2i(1,0),Vector2i(-1,0),Vector2i(0,1)]:
		var np=pos+d
		if np.x>=0 and np.x<SIZE and np.y>=0 and np.y<SIZE:
			if tile_active[np.x][np.y] and not _is_occupied_full(np): moves.append(np)
	return moves

func _get_skip_moves(pos:Vector2i)->Array:
	var moves=[]
	for d in [Vector2i(0,-1),Vector2i(1,0),Vector2i(-1,0),Vector2i(0,1)]:
		var jump=pos+d*2
		if jump.x>=0 and jump.x<SIZE and jump.y>=0 and jump.y<SIZE:
			if tile_active[jump.x][jump.y] and not _is_occupied_full(jump): moves.append(jump)
	return moves

func _has_any_open_tile()->bool:
	for x in range(SIZE):
		for y in range(SIZE):
			if tile_active[x][y] and not _is_occupied_full(Vector2i(x,y)): return true
	return false

func _player_can_move()->bool:
	if _get_valid_moves(player_pos).size()>0: return true
	if skip_cards>0 and _get_skip_moves(player_pos).size()>0: return true
	if teleport_cards>0 and _has_any_open_tile(): return true
	return false

func _ai_can_move(i:int)->bool:
	if _get_valid_moves(ai_positions[i]).size()>0: return true
	if ai_skip_cards[i]>0 and _get_skip_moves(ai_positions[i]).size()>0: return true
	if ai_teleport_cards[i]>0 and _has_any_open_tile(): return true
	return false

func _peer_can_move()->bool:
	if _get_valid_moves(peer_pos).size()>0: return true
	return true  # simplified; peer handles own cards

# ─────────────────────────────────────────────────────────────────────────
#  WIN / LOSE
# ─────────────────────────────────────────────────────────────────────────
func _check_win():
	if game_over: return
	if online_mode:
		_check_win_online()
	else:
		_check_win_ai()

func _check_win_ai():
	var all_trapped=true
	for i in range(num_opponents):
		if _ai_can_move(i): all_trapped=false; break
	if all_trapped:
		game_over=true; timer_running=false; _show_result("YOU WIN!"); return
	if not _player_can_move():
		game_over=true; timer_running=false
		player_node.visible=false; player_blocker_node.visible=false
		_show_result("YOU LOSE")

func _check_win_online():
	# Simple: if a player can't move from their position, the OTHER player wins
	if not _player_can_move():
		game_over=true; timer_running=false
		var lose_msg="YOU LOSE"
		_send_action({"act":"game_over","msg":"YOU WIN!"})
		player_node.visible=false; player_blocker_node.visible=false
		_show_result(lose_msg)
	elif not _peer_can_move():
		game_over=true; timer_running=false
		_send_action({"act":"game_over","msg":"YOU LOSE"})
		_show_result("YOU WIN!")

func _show_result(msg:String):
	var mins=int(elapsed_time)/60; var secs=int(elapsed_time)%60
	result_overlay=Node2D.new(); result_overlay.name="ResultOverlay"
	game_screen.add_child(result_overlay)
	var dim=ColorRect.new(); dim.size=Vector2(480,854); dim.color=Color(0,0,0,0.76)
	result_overlay.add_child(dim)
	var box=ColorRect.new(); box.size=Vector2(340,310); box.position=Vector2(70,265)
	box.color=COL_WOOD_PANEL; result_overlay.add_child(box)
	var rl=Label.new(); rl.text=msg
	rl.add_theme_font_size_override("font_size",48)
	rl.add_theme_color_override("font_color",Color(1.0,0.85,0.2))
	rl.position=Vector2(40,20); box.add_child(rl)
	var tl=Label.new(); tl.text="Match time: %d:%02d" % [mins,secs]
	tl.add_theme_font_size_override("font_size",18)
	tl.add_theme_color_override("font_color",Color.WHITE)
	tl.position=Vector2(50,90); box.add_child(tl)
	var ab=Button.new(); ab.text="PLAY AGAIN"
	ab.size=Vector2(280,50); ab.position=Vector2(30,135)
	ab.add_theme_font_size_override("font_size",20)
	ab.pressed.connect(_on_play_again); box.add_child(ab)
	var vb=Button.new(); vb.text="VIEW BOARD"
	vb.size=Vector2(280,50); vb.position=Vector2(30,198)
	vb.add_theme_font_size_override("font_size",20)
	vb.pressed.connect(_on_view_board); box.add_child(vb)
	var eb=Button.new(); eb.text="EXIT"
	eb.size=Vector2(280,50); eb.position=Vector2(30,261)
	eb.add_theme_font_size_override("font_size",20)
	eb.pressed.connect(func(): get_tree().quit()); box.add_child(eb)
	end_turn_btn.disabled=true; undo_btn.disabled=true

func _on_view_board():
	result_overlay.hide()
	board_view_overlay=Node2D.new(); board_view_overlay.name="BoardViewOverlay"
	game_screen.add_child(board_view_overlay)
	var catcher=ColorRect.new(); catcher.size=Vector2(480,854); catcher.color=Color(0,0,0,0)
	catcher.mouse_filter=Control.MOUSE_FILTER_STOP; board_view_overlay.add_child(catcher)
	var hint=Label.new(); hint.text="Tap anywhere to return"
	hint.add_theme_font_size_override("font_size",15)
	hint.add_theme_color_override("font_color",Color(1,1,1,0.80))
	var pill=ColorRect.new(); pill.size=Vector2(280,30); pill.position=Vector2(100,8)
	pill.color=Color(0,0,0,0.55); board_view_overlay.add_child(pill)
	hint.position=Vector2(108,12); board_view_overlay.add_child(hint)

func _on_view_board_close():
	if board_view_overlay: board_view_overlay.queue_free(); board_view_overlay=null
	if result_overlay: result_overlay.show()

func _on_play_again():
	if online_mode:
		# Reconnect to a new game — just go back to lobby for simplicity
		game_screen.queue_free(); game_screen=null
		online_mode=false
		home_screen.show()
	else:
		game_screen.queue_free(); game_screen=null
		elapsed_time=0.0; timer_running=true; _build_game()

func _show_disconnect_overlay():
	if game_over: return
	game_over=true; timer_running=false
	var ov=ColorRect.new(); ov.size=Vector2(480,854); ov.color=Color(0,0,0,0.7)
	if game_screen: game_screen.add_child(ov)
	var box=ColorRect.new(); box.size=Vector2(340,200); box.position=Vector2(70,327)
	box.color=COL_WOOD_PANEL; ov.add_child(box)
	var lbl=Label.new(); lbl.text="Opponent\nDisconnected"
	lbl.add_theme_font_size_override("font_size",28)
	lbl.add_theme_color_override("font_color",Color.WHITE)
	lbl.position=Vector2(50,20); box.add_child(lbl)
	var btn=Button.new(); btn.text="MAIN MENU"
	btn.size=Vector2(280,50); btn.position=Vector2(30,130)
	btn.add_theme_font_size_override("font_size",20)
	btn.pressed.connect(func():
		game_screen.queue_free(); game_screen=null
		online_mode=false; home_screen.show())
	box.add_child(btn)

# ─────────────────────────────────────────────────────────────────────────
#  EXIT
# ─────────────────────────────────────────────────────────────────────────
func _on_exit_pressed():
	var ov=ColorRect.new(); ov.size=Vector2(480,854); ov.color=Color(0,0,0,0.7)
	ov.name="ExitOverlay"; game_screen.add_child(ov)
	var box=ColorRect.new(); box.size=Vector2(300,180); box.position=Vector2(90,330)
	box.color=COL_WOOD_PANEL; ov.add_child(box)
	var lbl=Label.new(); lbl.text="Leave match?"
	lbl.add_theme_font_size_override("font_size",22)
	lbl.add_theme_color_override("font_color",Color.WHITE)
	lbl.position=Vector2(50,20); box.add_child(lbl)
	var yes=Button.new(); yes.text="YES"; yes.size=Vector2(110,50); yes.position=Vector2(20,100)
	yes.pressed.connect(_on_exit_confirm); box.add_child(yes)
	var no=Button.new(); no.text="NO"; no.size=Vector2(110,50); no.position=Vector2(160,100)
	no.pressed.connect(func(): ov.queue_free()); box.add_child(no)

func _on_exit_confirm():
	timer_running=false
	if online_mode and ws.get_ready_state()==WebSocketPeer.STATE_OPEN:
		ws.close()
	ws_connected=false; online_mode=false
	game_screen.queue_free(); game_screen=null; home_screen.show()

# ─────────────────────────────────────────────────────────────────────────
#  SAVE / UNDO
# ─────────────────────────────────────────────────────────────────────────
func _save_state():
	if online_mode: return   # no undo in online play
	var ta=[]
	for x in range(SIZE):
		ta.append([])
		for y in range(SIZE): ta[x].append(tile_active[x][y])
	history.append({
		"player_pos":player_pos,"player_blocker":player_blocker,
		"ai_positions":ai_positions.duplicate(),
		"ai_blocker_positions":ai_blocker_positions.duplicate(),
		"has_moved":has_moved,"blocker_moved":blocker_moved,
		"card_used":card_used,"remove_cards":remove_cards,
		"skip_cards":skip_cards,"teleport_cards":teleport_cards,"tile_active":ta})
	undo_btn.disabled=false

func _on_undo():
	if history.is_empty(): return
	var s=history.pop_back()
	player_pos=s.player_pos; player_blocker=s.player_blocker
	ai_positions=s.ai_positions.duplicate()
	ai_blocker_positions=s.ai_blocker_positions.duplicate()
	has_moved=s.has_moved; blocker_moved=s.blocker_moved
	card_used=s.card_used; remove_cards=s.remove_cards
	skip_cards=s.skip_cards; teleport_cards=s.teleport_cards
	active_card=""; token_selected=false; blocker_selected=false
	for x in range(SIZE):
		for y in range(SIZE):
			tile_active[x][y]=s.tile_active[x][y]
			var tile=tile_nodes[x][y] as WoodTile
			if tile_active[x][y]: tile.show(); tile.clear_highlight()
			else: tile.hide()
	remove_card_btn.text="✕\nx%d" % remove_cards
	skip_card_btn.text="↷\nx%d" % skip_cards
	teleport_card_btn.text="✦\nx%d" % teleport_cards
	end_turn_btn.disabled=not has_moved; undo_btn.disabled=history.is_empty()
	_update_card_buttons(); _clear_highlights(); _update_positions()

# ─────────────────────────────────────────────────────────────────────────
#  CARD ACTIONS
# ─────────────────────────────────────────────────────────────────────────
func _update_card_buttons():
	remove_card_btn.disabled   = card_used or remove_cards==0   or not player_turn
	skip_card_btn.disabled     = card_used or skip_cards==0     or not player_turn or has_moved
	teleport_card_btn.disabled = card_used or teleport_cards==0 or not player_turn or has_moved

func _on_remove_card():
	if card_used_this_turn: return
	card_used_this_turn=true
	if not player_turn or card_used or remove_cards==0: return
	active_card="remove"; token_selected=false; blocker_selected=false
	_clear_highlights(); _highlight_outer(COL_TILE_HL_RM)

func _on_skip_card():
	if card_used_this_turn: return
	card_used_this_turn=true
	if not player_turn or card_used or has_moved or skip_cards==0: return
	active_card="skip"; token_selected=false; blocker_selected=false
	_clear_highlights(); _highlight_cells(_get_skip_moves(player_pos),COL_TILE_HL_P)

func _on_teleport_card():
	if card_used_this_turn: return
	card_used_this_turn=true
	if not player_turn or card_used or has_moved or teleport_cards==0: return
	active_card="teleport"; token_selected=false; blocker_selected=false
	_clear_highlights(); _highlight_teleport_tiles(COL_TILE_HL_P)

# ─────────────────────────────────────────────────────────────────────────
#  INPUT
# ─────────────────────────────────────────────────────────────────────────
func _input(event):
	if game_screen==null or not game_screen.visible: return
	if not (event is InputEventMouseButton and event.pressed): return
	if board_view_overlay!=null and is_instance_valid(board_view_overlay):
		_on_view_board_close(); return
	if game_over or not player_turn: return

	var x    = int((event.position.x-offset.x)/(TILE_SIZE+GAP))
	var y    = int((event.position.y-offset.y)/(TILE_SIZE+GAP))
	var cell = Vector2i(x,y)

	# ── remove card ────────────────────────────────────────────────────
	if active_card=="remove":
		if x>=0 and x<SIZE and y>=0 and y<SIZE:
			if tile_active[x][y] and not _is_occupied_full(cell) and _is_outer(x,y):
				if not online_mode: _save_state()
				tile_active[x][y]=false
				remove_cards-=1; card_used=true; active_card=""
				remove_card_btn.text="✕\nx%d" % remove_cards
				_update_card_buttons(); _clear_highlights()
				if online_mode:
					_send_action({"act":"remove_tile","x":x,"y":y})
				await _animate_tile_remove(x,y)
		return

	# ── skip card ──────────────────────────────────────────────────────
	if active_card=="skip":
		if cell in highlighted:
			if not online_mode: _save_state()
			var from=player_pos; player_pos=cell
			has_moved=true; skip_cards-=1; card_used=true; active_card=""
			skip_card_btn.text="↷\nx%d" % skip_cards
			end_turn_btn.disabled=false; _update_card_buttons(); _clear_highlights()
			if online_mode:
				_send_action({"act":"skip_move","x":cell.x,"y":cell.y})
			await _animate_skip(player_node,from,player_pos); _check_win()
		return

	# ── teleport card ──────────────────────────────────────────────────
	if active_card=="teleport":
		if cell in highlighted:
			if not online_mode: _save_state()
			player_pos=cell; has_moved=true
			teleport_cards-=1; card_used=true; active_card=""
			teleport_card_btn.text="✦\nx%d" % teleport_cards
			end_turn_btn.disabled=false; _update_card_buttons(); _clear_highlights()
			if online_mode:
				_send_action({"act":"teleport_move","x":cell.x,"y":cell.y})
			await _animate_teleport(player_node,player_pos); _check_win()
		return

	# ── select player token ────────────────────────────────────────────
	if (event.position-player_node.position).length()<=30 and not has_moved:
		if not online_mode: _save_state()
		token_selected=true; blocker_selected=false
		(player_node as RoundToken).set_selected(true)
		_highlight_adjacent(player_pos,COL_TILE_HL_P); return

	# ── select blockers ────────────────────────────────────────────────
	if has_moved and not blocker_moved:
		if (event.position-player_blocker_node.position).length()<=26:
			if not online_mode: _save_state()
			blocker_selected=true; selected_blocker="player"; token_selected=false
			(player_blocker_node as RoundBlocker).set_selected(true)
			_highlight_adjacent(player_blocker,COL_TILE_HL_P); return
		# In online mode, also allow moving the peer's blocker
		if online_mode and (event.position-peer_blocker_node.position).length()<=26:
			if not online_mode: _save_state()
			blocker_selected=true; selected_blocker="peer"; token_selected=false
			(peer_blocker_node as RoundBlocker).set_selected(true)
			_highlight_adjacent(peer_blocker,COL_TILE_HL_P); return
		# vs AI blocker selection
		if not online_mode:
			for i in range(num_opponents):
				if (event.position-ai_blocker_nodes[i].position).length()<=26:
					_save_state(); blocker_selected=true; selected_blocker="ai_%d"%i
					token_selected=false
					(ai_blocker_nodes[i] as RoundBlocker).set_selected(true)
					_highlight_adjacent(ai_blocker_positions[i],COL_TILE_HL_P); return

	# ── move token ─────────────────────────────────────────────────────
	if token_selected:
		if cell in highlighted:
			var from=player_pos; player_pos=cell
			token_selected=false; has_moved=true
			(player_node as RoundToken).set_selected(false)
			end_turn_btn.disabled=false; _clear_highlights()
			if online_mode:
				_send_action({"act":"move_token","x":cell.x,"y":cell.y})
			await _animate_move(player_node,player_pos); _check_win()
		else:
			token_selected=false
			(player_node as RoundToken).set_selected(false); _clear_highlights()
		return

	# ── move blocker ───────────────────────────────────────────────────
	if blocker_selected:
		if cell in highlighted:
			if selected_blocker=="player":
				player_blocker=cell
				(player_blocker_node as RoundBlocker).set_selected(false)
				_clear_highlights()
				if online_mode:
					_send_action({"act":"move_blocker","which":"player","x":cell.x,"y":cell.y})
				await _animate_move(player_blocker_node,player_blocker)
			elif selected_blocker=="peer" and online_mode:
				peer_blocker=cell
				(peer_blocker_node as RoundBlocker).set_selected(false)
				_clear_highlights()
				_send_action({"act":"move_blocker","which":"peer","x":cell.x,"y":cell.y})
				await _animate_move(peer_blocker_node,peer_blocker)
			else:
				var idx=int(selected_blocker.split("_")[1])
				ai_blocker_positions[idx]=cell
				(ai_blocker_nodes[idx] as RoundBlocker).set_selected(false)
				_clear_highlights()
				await _animate_move(ai_blocker_nodes[idx],ai_blocker_positions[idx])
			blocker_selected=false; blocker_moved=true
		else:
			blocker_selected=false
			(player_blocker_node as RoundBlocker).set_selected(false)
			if peer_blocker_node: (peer_blocker_node as RoundBlocker).set_selected(false)
			if not online_mode:
				for i in range(num_opponents):
					(ai_blocker_nodes[i] as RoundBlocker).set_selected(false)
			_clear_highlights()
		return

# ─────────────────────────────────────────────────────────────────────────
#  END TURN / AI
# ─────────────────────────────────────────────────────────────────────────
func _on_end_turn():
	card_used_this_turn=false
	player_turn=false; has_moved=false; blocker_moved=false
	card_used=false; active_card=""; token_selected=false; blocker_selected=false
	end_turn_btn.disabled=true; undo_btn.disabled=true
	history.clear(); _clear_highlights()

	if online_mode:
		_send_action({"act":"end_turn"})
		if turn_label: turn_label.text="OPPONENT'S TURN"
		return

	await get_tree().process_frame
	_run_ai_turns()

func _run_ai_turns():
	for i in range(num_opponents):
		if game_over: break
		current_ai=i; turn_label.text="OPPONENT %d" % (i+1)
		await _ai_move_single(i); _check_win()
	if not game_over: turn_label.text="YOUR TURN"; player_turn=true; _update_card_buttons()

func _ai_move_single(i:int):
	var dirs=[Vector2i(0,-1),Vector2i(1,0),Vector2i(-1,0),Vector2i(0,1)]
	await get_tree().create_timer(0.5).timeout
	if ai_remove_cards[i]>0:
		var best=Vector2i(-1,-1); var best_score=-1
		for x in range(SIZE):
			for y in range(SIZE):
				var cell=Vector2i(x,y)
				if not tile_active[x][y] or _is_occupied(cell): continue
				if _is_outer(x,y):
					var score=0
					for d in dirs:
						if player_pos+d==cell: score+=2
					if score>best_score: best_score=score; best=cell
		if best!=Vector2i(-1,-1) and best_score>0:
			(tile_nodes[best.x][best.y] as WoodTile).set_highlight(
				Color(AI_COLORS[i].r,AI_COLORS[i].g,AI_COLORS[i].b,0.6))
			await get_tree().create_timer(0.3).timeout
			tile_active[best.x][best.y]=false
			ai_remove_cards[i]-=1
			ai_card_labels[i][0].text="✕x%d" % ai_remove_cards[i]
			await _animate_tile_remove(best.x,best.y)
	await get_tree().create_timer(0.25).timeout
	var moves=_get_valid_moves(ai_positions[i])
	var chosen=Vector2i(-1,-1)
	if moves.size()>0:
		var bm=moves[0]; var bs=999
		for m in moves:
			var d=abs(m.x-player_pos.x)+abs(m.y-player_pos.y)
			if d<bs: bs=d; bm=m
		chosen=bm
	elif ai_skip_cards[i]>0:
		var sm=_get_skip_moves(ai_positions[i])
		if sm.size()>0:
			chosen=sm[randi()%sm.size()]
			ai_skip_cards[i]-=1; ai_card_labels[i][1].text="↷x%d" % ai_skip_cards[i]
	elif ai_teleport_cards[i]>0 and _has_any_open_tile():
		var open=[]
		for x in range(SIZE):
			for y in range(SIZE):
				if tile_active[x][y] and not _is_occupied(Vector2i(x,y)): open.append(Vector2i(x,y))
		if open.size()>0:
			chosen=open[randi()%open.size()]
			ai_teleport_cards[i]-=1; ai_card_labels[i][2].text="✦x%d" % ai_teleport_cards[i]
	for m in _get_valid_moves(ai_positions[i]):
		(tile_nodes[m.x][m.y] as WoodTile).set_highlight(
			Color(AI_COLORS[i].r,AI_COLORS[i].g,AI_COLORS[i].b,0.42))
	await get_tree().create_timer(0.4).timeout; _clear_highlights()
	if chosen!=Vector2i(-1,-1):
		ai_positions[i]=chosen
		await _animate_move(ai_tokens[i],ai_positions[i])
	await get_tree().create_timer(0.2).timeout
	var bp=ai_blocker_positions[i]; var bd=999
	for d in dirs:
		var np=ai_blocker_positions[i]+d
		if np.x>=0 and np.x<SIZE and np.y>=0 and np.y<SIZE:
			if tile_active[np.x][np.y] and not _is_occupied(np):
				var dist=abs(np.x-player_pos.x)+abs(np.y-player_pos.y)
				if dist<bd: bd=dist; bp=np
	if bp!=ai_blocker_positions[i]:
		ai_blocker_positions[i]=bp
		await _animate_move(ai_blocker_nodes[i],ai_blocker_positions[i])
	else:
		_update_positions()
