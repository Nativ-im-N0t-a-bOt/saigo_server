extends Node2D

var radius = 31.0
var col = Color.WHITE
var outline = Color(0, 0, 0, 0.4)

func set_color(c: Color):
	col = c
	queue_redraw()

func _draw():
	draw_circle(Vector2.ZERO, radius, outline)
	draw_circle(Vector2.ZERO, radius - 3, col)
	draw_circle(Vector2.ZERO, radius - 10, col.lightened(0.4))
