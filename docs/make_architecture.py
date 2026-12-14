"""Draw the module structure of the Lean formalization.

The dependency graph is read from the `import` lines of every .lean file under lean/, and the line counts are
counted as `wc -l` counts them (newline characters). The script writes

    docs/figures/architecture-light.svg   dark text, transparent background (GitHub light mode)
    docs/figures/architecture-dark.svg    light text, transparent background (GitHub dark mode)

and prints the module and line counts. Standard library only (Python 3.11 or later):

    python docs/make_architecture.py

An arrow from A to B means that B imports A. Rows go from the foundations (top) to the main theorem (bottom). The
short notes in the boxes (for the proof modules, the results of the paper they prove) are taken from the "Modules"
table of lean/README.md; everything else is computed from the files.
"""

from __future__ import annotations

import json
import sys
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
OUT = ROOT / "docs" / "figures"

# Notes under each module name, from the "Modules" table of lean/README.md. The order of this dictionary is the
# left-to-right order within a row. A line in backticks is set in a monospaced font.
NOTES: dict[str, list[str]] = {
    "QuittingGames.Basic": ["definitions"],
    "QuittingGames.Interfaces": ["the facts each", "module proves"],
    "QuittingGames.OneShot": ["Lem. 3.1, 3.2,", "3.4, 4.2, 4.3"],
    "QuittingGames.Payoff": ["Lem. 3.5–3.6,", "Cor. 3.7,", "Thm 5.5 (ii, iii)"],
    "QuittingGames.Potential": ["Prop. 3.8"],
    "QuittingGames.Degree": ["Lem. 4.1"],
    "QuittingGames.LocalIndex": ["Lem. 4.3, 4.4"],
    "QuittingGames.Collar": ["Lem. 5.1, App. A"],
    "QuittingGames.Topology": ["Lem. 4.5, 5.2,", "5.3, Prop. 5.4"],
    "QuittingGames.Brouwer.Core": ["Heinz integral"],
    "QuittingGames.Brouwer.Approx": ["smooth", "approximation"],
    "QuittingGames.Brouwer.Deg": ["degree and its", "three properties"],
    "QuittingGames.Main": ["Theorem 5.5 and the Main Theorem", "`QG.main`"],
}

# Labels of the two parts: modules directly in QuittingGames/ (key None) and each subfolder.
GROUP_TEXT = {None: "Game-theoretic part", "Brouwer": "the topological degree; imports only Mathlib"}

FONT = "-apple-system, BlinkMacSystemFont, 'Segoe UI', 'Noto Sans', Helvetica, Arial, sans-serif"
MONO = "ui-monospace, SFMono-Regular, 'SF Mono', Menlo, Consolas, 'Liberation Mono', monospace"

# `label` and `note` colour the text outside the boxes. They are mid greys that stay readable (contrast at least
# 3:1) if GitHub shows a variant on the other background, which happens when the GitHub theme and the system
# colour scheme differ.
THEMES = {
    "light": dict(text="#1f2328", muted="#59636e", box="#ffffff", stroke="#d1d9e0", edge="#818b98",
                  group="#9198a1", accent="#0969da", accent_fill="#ddf4ff", label="#59636e", note="#6e7781"),
    "dark": dict(text="#f0f6fc", muted="#9198a1", box="#151b23", stroke="#3d444d", edge="#6e7681",
                 group="#656c76", accent="#4493f8", accent_fill="#0f2a4d", label="#848d97", note="#768390"),
}

# Geometry (SVG user units = CSS pixels before scaling).
BOX_W = 118          # width of a module box
GAP_X = 14           # horizontal gap between boxes
PITCH = BOX_W + GAP_X
GAP_Y = 54           # vertical gap between rows
NAME_PT, NOTE_PT, COUNT_PT = 15, 12, 11.5
NOTE_LEAD = 15       # line spacing of the notes
COUNT_GAP = 7        # extra space above the line count, so that it does not read as a further note
PAD_Y = 11
GROUP_PAD = 9
GROUP_LABEL_H = 36
CHANNEL = 16         # distance of the routing channel from the rightmost box
MARGIN = 10


@dataclass
class Module:
    name: str
    path: Path
    lines: int
    imports: list[str]
    depth: int = 0
    col: float = 0.0
    group: str | None = None
    x: float = 0.0
    y: float = 0.0
    w: float = BOX_W
    h: float = 0.0
    importers: list[str] = field(default_factory=list)


def header_imports(text: str) -> list[str]:
    """The modules named by the `import` commands at the top of a Lean file."""
    imports, in_block = [], False
    for raw in text.splitlines():
        line = raw.strip()
        if in_block:
            in_block = "-/" not in line
            continue
        if line.startswith("/-"):
            in_block = "-/" not in line[2:]
            continue
        if not line or line.startswith("--"):
            continue
        if line.startswith("import "):
            imports.extend(line.split()[1:])
            continue
        break
    return imports


def read_library() -> tuple[str, dict[str, Module], str]:
    lib = tomllib.loads((LEAN / "lakefile.toml").read_text(encoding="utf-8"))["lean_lib"][0]["name"]
    manifest = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    mods: dict[str, Module] = {}
    for path in sorted(LEAN.rglob("*.lean")):
        rel = path.relative_to(LEAN)
        if rel.parts[0].startswith(".") or rel.name == "lakefile.lean":
            continue  # .lake/ (dependencies, build output)
        data = path.read_bytes()
        name = ".".join(rel.with_suffix("").parts)
        mods[name] = Module(name, path, data.count(b"\n"), header_imports(data.decode("utf-8")))
    return lib, mods, mathlib_rev


def layout(lib: str, mods: dict[str, Module]) -> tuple[list[Module], Module, list[tuple[str, str]], float, float]:
    nodes = {n: m for n, m in mods.items() if n != lib}           # the root file only re-exports
    missing = sorted(set(nodes) - set(NOTES)) + sorted(set(NOTES) - set(nodes))
    if missing:
        sys.exit(f"NOTES and the modules under lean/ differ: {missing}")
    edges = [(i, n) for n, m in nodes.items() for i in m.imports if i in nodes]
    for i, n in edges:
        nodes[i].importers.append(n)

    def depth(n: str) -> int:
        ins = [i for i in nodes[n].imports if i in nodes]
        return 0 if not ins else 1 + max(depth(i) for i in ins)

    for m in nodes.values():
        m.depth = depth(m.name)
        parts = m.name.split(".")
        m.group = parts[1] if len(parts) > 2 else None             # a subfolder such as Brouwer/
    sinks = [m for m in nodes.values() if not m.importers]
    if len(sinks) != 1:
        sys.exit(f"expected one module that nothing imports, found {[m.name for m in sinks]}")
    sink = sinks[0]
    order = {n: k for k, n in enumerate(NOTES)}
    rows: dict[int, list[Module]] = {}
    for m in sorted(nodes.values(), key=lambda m: order[m.name]):
        rows.setdefault(m.depth, []).append(m)

    # Columns. The main group is centred on its widest row; a subfolder group is placed at the right, each module
    # under the mean of its parents in the group, or right-aligned if it has none.
    main_rows = {d: [m for m in ms if m.group is None and m is not sink] for d, ms in rows.items()}
    width = max(len(ms) for ms in main_rows.values())
    for d, ms in main_rows.items():
        for k, m in enumerate(ms):
            m.col = (width - len(ms)) / 2 + k
    sink.col = (width - 1) / 2
    for d in sorted(rows):
        side = [m for m in rows[d] if m.group is not None]
        free = [m for m in side if not any(nodes[i].group == m.group for i in m.imports if i in nodes)]
        for k, m in enumerate(free):
            m.col = width - len(free) + k
        for m in side:
            if m not in free:
                ps = [nodes[i].col for i in m.imports if i in nodes and nodes[i].group == m.group]
                m.col = sum(ps) / len(ps)
        for a in rows[d]:
            for b in rows[d]:
                if a is not b and abs(a.col - b.col) < 1 and sink not in (a, b):
                    sys.exit(f"boxes overlap: {a.name}, {b.name}")

    # Sizes and positions.
    def box_h(m: Module) -> float:
        return 2 * PAD_Y + NAME_PT + 6 + NOTE_LEAD * len(NOTES[m.name]) + COUNT_GAP + COUNT_PT + 2

    row_h = {d: max(box_h(m) for m in ms) for d, ms in rows.items()}
    top = MARGIN + GROUP_LABEL_H + GROUP_PAD
    y = top
    row_y = {}
    for d in sorted(rows):
        row_y[d] = y
        y += row_h[d] + GAP_Y
    height = y - GAP_Y + MARGIN
    for m in nodes.values():
        m.w = 2 * PITCH - GAP_X if m is sink else BOX_W
        m.x = MARGIN + m.col * PITCH + BOX_W / 2 - m.w / 2
        m.y, m.h = row_y[m.depth], row_h[m.depth]
    right = max(m.x + m.w for m in nodes.values())
    width_px = right + CHANNEL + MARGIN
    return list(nodes.values()), sink, edges, width_px, height


def text_el(x, y, s, size, fill, weight=None, anchor="middle", mono=False):
    w = f' font-weight="{weight}"' if weight else ""
    fam = MONO if mono else FONT
    return (f'<text x="{x:.1f}" y="{y:.1f}" font-family="{escape(fam, {chr(39): "&apos;"})}" font-size="{size}"'
            f'{w} fill="{fill}" text-anchor="{anchor}">{escape(s)}</text>')


def render(nodes: list[Module], sink: Module, edges, width: float, height: float, theme: dict) -> str:
    by = {m.name: m for m in nodes}
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width:.0f}" height="{height:.0f}" '
           f'viewBox="0 0 {width:.0f} {height:.0f}" role="img" aria-labelledby="title desc">',
           '<title id="title">Module structure of the Lean formalization</title>',
           '<desc id="desc">Import graph of the files in lean/QuittingGames. An arrow from A to B means that B '
           'imports A. Main.lean, which proves QG.main, is at the bottom.</desc>',
           '<defs>'
           f'<marker id="arrow" viewBox="0 0 10 10" refX="10" refY="5" markerWidth="7" markerHeight="7" '
           f'markerUnits="userSpaceOnUse" orient="auto"><path d="M0,0 L10,5 L0,10 z" fill="{theme["edge"]}"/>'
           f'</marker></defs>']

    # Subfolder groups: a dashed frame with a two-line label.
    for g in sorted({m.group for m in nodes if m.group}):
        ms = [m for m in nodes if m.group == g]
        x0 = min(m.x for m in ms) - GROUP_PAD
        x1 = max(m.x + m.w for m in ms) + GROUP_PAD
        y0 = min(m.y for m in ms) - GROUP_PAD - GROUP_LABEL_H
        y1 = max(m.y + m.h for m in ms) + GROUP_PAD
        out.append(f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{x1 - x0:.1f}" height="{y1 - y0:.1f}" rx="10" '
                   f'fill="none" stroke="{theme["group"]}" stroke-width="1" stroke-dasharray="4 3"/>')
        lines = sum(m.lines for m in ms)
        out.append(text_el(x0 + 10, y0 + 16, f"{g}/  ·  {len(ms)} files, {lines:,} lines", 12, theme["label"],
                           weight=600, anchor="start"))
        out.append(text_el(x0 + 10, y0 + 31, GROUP_TEXT[g], 11.5, theme["note"], anchor="start"))

    # The rest of the library: a label at the top left, aligned with the group labels; a legend at the bottom left.
    rest = [m for m in nodes if not m.group]
    y0 = min(m.y for m in nodes) - GROUP_PAD - GROUP_LABEL_H
    out.append(text_el(MARGIN, y0 + 16, f"{GROUP_TEXT[None]}  ·  {len(rest)} files, "
                       f"{sum(m.lines for m in rest):,} lines", 12, theme["label"], weight=600, anchor="start"))
    out.append(text_el(MARGIN, sink.y + sink.h - 4, "An arrow from A to B: B imports A.", 11.5, theme["note"],
                       anchor="start"))

    # Edges: orthogonal, leaving a box at the bottom and entering at the top. An edge that skips rows runs
    # down a channel to the right of all boxes.
    def bus_y(m: Module) -> float:
        return m.y - GAP_Y / 2 + 4

    paths = []
    for i, n in edges:
        a, b = by[i], by[n]
        ax, bx = a.x + a.w / 2, b.x + b.w / 2
        if b.depth - a.depth == 1:
            d = f"M{ax:.1f},{a.y + a.h:.1f} V{bus_y(b):.1f} H{bx:.1f} V{b.y:.1f}"
        else:
            xr = max(m.x + m.w for m in nodes) + CHANNEL
            ym = a.y + a.h / 2
            d = f"M{a.x + a.w:.1f},{ym:.1f} H{xr:.1f} V{bus_y(b):.1f} H{bx:.1f} V{b.y:.1f}"
        paths.append(d)
    for d in paths:
        out.append(f'<path d="{d}" fill="none" stroke="{theme["edge"]}" stroke-width="1.2" '
                   f'stroke-linejoin="round" marker-end="url(#arrow)"/>')

    # Boxes.
    for m in nodes:
        main = m is sink
        fill, stroke, sw = ((theme["accent_fill"], theme["accent"], 1.6) if main
                            else (theme["box"], theme["stroke"], 1))
        out.append(f'<rect x="{m.x:.1f}" y="{m.y:.1f}" width="{m.w:.1f}" height="{m.h:.1f}" rx="6" '
                   f'fill="{fill}" stroke="{stroke}" stroke-width="{sw}"/>')
        notes = NOTES[m.name]
        cx = m.x + m.w / 2
        y = m.y + PAD_Y + NAME_PT - 2           # names aligned along a row, line counts at the bottom
        label = m.name.split(".")[-1]
        out.append(text_el(cx, y, label, NAME_PT, theme["accent"] if main else theme["text"], weight=600))
        y += 6
        for s in notes:
            y += NOTE_LEAD
            mono = s.startswith("`") and s.endswith("`")
            out.append(text_el(cx, y, s.strip("`"), NOTE_PT - (0.5 if mono else 0),
                               theme["accent"] if mono else theme["muted"], mono=mono))
        out.append(text_el(cx, m.y + m.h - PAD_Y - 1, f"{m.lines:,} lines", COUNT_PT, theme["muted"]))
    out.append("</svg>")
    return "\n".join(out) + "\n"


def main() -> None:
    lib, mods, mathlib_rev = read_library()
    nodes, sink, edges, width, height = layout(lib, mods)
    OUT.mkdir(parents=True, exist_ok=True)
    for name, theme in THEMES.items():
        path = OUT / f"architecture-{name}.svg"
        path.write_text(render(nodes, sink, edges, width, height, theme), encoding="utf-8", newline="\n")
        print(f"wrote {path.relative_to(ROOT).as_posix()} ({width:.0f} x {height:.0f})")

    groups: dict[str, list[Module]] = {}
    for m in nodes:
        groups.setdefault(m.group or lib, []).append(m)
    total = sum(m.lines for m in mods.values())
    print(f"\n{len(mods)} files, {total:,} lines (Mathlib {mathlib_rev[:12]}); {len(edges)} imports inside the library")
    for g, ms in groups.items():
        print(f"  {g + '/' if g != lib else 'game-theoretic part'}: {len(ms)} files, {sum(m.lines for m in ms):,} lines")
        for m in sorted(ms, key=lambda m: (m.depth, m.name)):
            print(f"    {m.name:32s} {m.lines:5d}  row {m.depth}")
    print(f"  root file {lib}.lean: {mods[lib].lines} lines, imports {', '.join(mods[lib].imports)}")
    print(f"  main theorem in {sink.name}")


if __name__ == "__main__":
    main()
