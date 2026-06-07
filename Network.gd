extends Node

var ws := WebSocketPeer.new()
var connected := false

func _ready():
	ws.connect_to_url("ws://127.0.0.1:3000")
	print("Connecting to multiplayer server...")

	# wait a moment, then send test message
	await get_tree().create_timer(1.0).timeout
	send("hello from godot")

func _process(delta):
	ws.poll()

	var state = ws.get_ready_state()

	if state == WebSocketPeer.STATE_OPEN and not connected:
		connected = true
		print("CONNECTED TO SERVER")

	if state == WebSocketPeer.STATE_OPEN:
		while ws.get_available_packet_count() > 0:
			var msg = ws.get_packet().get_string_from_utf8()
			print("SERVER:", msg)

	elif state == WebSocketPeer.STATE_CLOSED:
		if connected:
			print("DISCONNECTED")
			connected = false

# SEND message to server
func send(msg: String):
	if ws.get_ready_state() == WebSocketPeer.STATE_OPEN:
		ws.send_text(msg)

# SAFE connection check
func is_ws_connected() -> bool:
	return ws.get_ready_state() == WebSocketPeer.STATE_OPEN
