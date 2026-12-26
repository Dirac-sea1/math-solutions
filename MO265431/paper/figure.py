"""Create the two views in Section 1 on page 2. This illustration is not proof input."""
from math import cos, pi
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor


def sample(n, alpha):
    m = n // 2
    d = cos(2*pi/n)
    lam = 1 - alpha / (n*n)
    values = [0.0]  # central offset u = 0
    sites = [0.0] * n
    for j in range(1, m + 1):
        values.append((values[-1] + d - cos((2*j + 1)*2*pi/n))/lam)
    for j, y in enumerate(values):
        sites[(2*j + 1) % n] = sites[(-2*j - 1) % n] = y
    return values, sites


def render(path):
    n, alpha = 51, 26
    orbit, grid = sample(n, alpha)
    c = canvas.Canvas(str(path), pagesize=(480,139), invariant=True)
    c.setTitle("Cell values in two orders")
    c.setAuthor("OpenAI Codex")
    ink = HexColor("#172E3E")
    blue = HexColor("#006962")
    ochre = HexColor("#AB4B27")
    grey = HexColor("#526877")
    rule = HexColor("#CCDBDC")
    for index, data in enumerate([grid, orbit]):
        x0 = 23 + 242 * index
        x1 = x0 + 210
        c.setFillColor(ink)
        c.setFont("Helvetica-Bold", 10)
        c.drawString(x0, 126, ["Around the circle", "Along the forward orbit"][index])
        c.setLineWidth(.6)
        c.setFont("Helvetica", 8)
        for i, label in enumerate(["0", "0.3", "0.6"]):
            y = 28 + 42*i
            c.setFillColor(grey)
            c.drawRightString(x0-5, y-2.7, label)
            c.setStrokeColor(rule)
            c.line(x0,y,x1,y)
        for i, val in enumerate(data):
            x = x0 + 210*i/(len(data)-1)
            y = 28 + 140*val/n
            color = blue if index or i % 2 else ochre
            if index and i > 0:
                c.setStrokeColor(blue)
                c.setLineWidth(1.2)
                c.line(xprev,yprev,x,y)
            if not index:
                c.setStrokeColor(color)
                c.setLineWidth(.55)
                c.line(x,28,x,y)
            c.setFillColor(color)
            c.circle(x,y,1.55,fill=1,stroke=0)
            xprev,yprev = x,y
            if i % (5 if index else 10) == 0:
                c.setFillColor(grey)
                c.drawCentredString(x,16,str(i))
        c.setFillColor(grey)
        c.setFont("Helvetica",8.6)
        c.drawCentredString((x0+x1)/2,2,["Physical grid index","Recurrence index j"][index])
    c.showPage()
    c.save()


if __name__ == "__main__":
    render(Path("Cells.pdf"))
