"""Finite certificates for flower decompositions in narrow strips."""
from collections import deque
import json
from pathlib import Path


def valids(width):
    M = 1 << width
    # Contributions to the degree of (r,j) from the preceding, same and
    # following row in the upper-right/lower-left antidiagonal orientation.
    def contribution(mask, j, shifts):
        return sum((mask >> c) & 1 for c in (j+d for d in shifts) if 0 <= c < width)
    up = [[contribution(m,j,(0,1)) for j in range(width)] for m in range(M)]
    middle = [[contribution(m,j,(-1,1)) for j in range(width)] for m in range(M)]
    down = [[contribution(m,j,(-1,0)) for j in range(width)] for m in range(M)]
    bits = [[j for j in range(width) if (m >> j) & 1] for m in range(M)]
    def admissible(a,b,c):
        return all(up[a][j]+middle[b][j]+down[c][j] in (3,6) for j in bits[b])
    return admissible


def states(width, admissible, forward):
    count = 1 << width
    visited = {(0,0)}
    queue = deque(visited)
    while queue:
        a,b = queue.popleft()
        for v in range(count):
            candidate, permitted = ((b,v), admissible(a,b,v)) if forward else ((v,a),admissible(v,a,b))
            if permitted and candidate not in visited:
                visited.add(candidate)
                queue.append(candidate)
    return visited


DELTAS = ((0,-1),(0,1),(-1,0),(-1,1),(1,0),(1,-1))


def check_window(rows, width):
    def occupied(r,c):
        return 0 <= c < width and (rows[r] >> c) & 1
    centers = {(r,c) for r in (1,2,3) for c in range(width) if occupied(r,c) and
               all(occupied(r+dr,c+dc) for dr,dc in DELTAS)}
    defects = []
    examined = 0
    for c in range(width):
        if occupied(2,c):
            examined += 1
            covering = sum((2+dr,c+dc) in centers for dr,dc in ((0,0),) + DELTAS)
            if covering != 1:
                defects.append((c,covering))
    return examined,defects


def narrow(width):
    admissible = valids(width)
    forward = states(width,admissible,True)
    backward = states(width,admissible,False)
    core = forward & backward
    edges = {(a,b):[c for c in range(1 << width) if (b,c) in core and admissible(a,b,c)]
             for a,b in core}
    windows = examined = 0
    for a,b in sorted(core):
        for c in edges[a,b]:
            for d in edges[b,c]:
                for e in edges[c,d]:
                    cells, defects = check_window((a,b,c,d,e), width)
                    assert not defects, (width,(a,b,c,d,e),defects)
                    windows += 1
                    examined += cells
    return {"width":width,"forward_closed":sorted(forward),"backward_closed":sorted(backward),
            "core_states":len(core),"core_edges":sum(map(len,edges.values())),
            "five_row_windows":windows,"occupied_central_sites_examined":examined,
            "defective_central_sites":0}


def counterexample():
    width = height = 7
    admissible = valids(width)
    backward = states(width,admissible,False)
    boards = []
    def extend(prefix):
        a,b = prefix[-2:]
        if len(prefix) == height+2:
            if admissible(a,b,0):
                boards.append(prefix[2:])
            return
        for c in range(1 << width):
            if (b,c) in backward and admissible(a,b,c):
                extend(prefix+(c,))
    extend((0,0))
    bad = []
    for board in boards:
        padded = (0,0)+board+(0,0)
        defects = []
        for r in range(height):
            _, d = check_window(padded[r:r+5],width)
            defects.extend((r,c,k) for c,k in d)
        if defects:
            rows = ["".join(str((m >> j) & 1) for j in range(width)) for m in board]
            bad.append({"rows_top_to_bottom":rows,
                        "first_defective_site_row_column_cover_count":defects[0],
                        "defective_sites":len(defects)})
    assert len(boards)==148 and len(bad)==1
    return {"width":width,"height":height,"total_valid":len(boards),
            "outside_flower_class":bad}


if __name__=="__main__":
    out = Path(__file__).resolve().parent
    item = {"strips":[narrow(w) for w in range(1,7)],"square_counterexample":counterexample()}
    (out/"width-certificates.json").write_text(json.dumps(item,separators=(",",":"))+"\n", encoding="utf-8")
    for q in item["strips"]:
        print(q["width"], q["core_states"], q["core_edges"], q["five_row_windows"],
              q["occupied_central_sites_examined"])
    print(item["square_counterexample"])
