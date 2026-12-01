"""Check certificates via geometric coordinate sets, with no generator imports."""
from collections import Counter
from functools import lru_cache
import itertools
import json
from pathlib import Path


def distance(u,v):
    dr,dc = u[0]-v[0],u[1]-v[1]
    return max(abs(dr),abs(dc),abs(dr+dc))


def support(rows,width):
    return {(r,c) for r,row in enumerate(rows) for c in range(width) if row & (1 << c)}


def strip(entry):
    width = entry["width"]
    M = 1 << width
    forward = set(map(tuple,entry["forward_closed"]))
    backward = set(map(tuple,entry["backward_closed"]))
    assert (0,0) in forward & backward
    assert all(0 <= x < M for pair in forward|backward for x in pair)

    @lru_cache(None)
    def legal(a,b,c):
        points = support([a,b,c],width)
        return all(sum(distance(v,w)==1 for w in points) in (3,6)
                   for v in points if v[0]==1)

    # Any path beginning at the blank pair stays in forward. Any path ending
    # at that pair stays in backward by the preceding-row version.
    for a,b in forward:
        assert all(not legal(a,b,c) or (b,c) in forward for c in range(M))
    for b,c in backward:
        assert all(not legal(a,b,c) or (a,b) in backward for a in range(M))

    core = forward & backward
    assert len(core)==entry["core_states"]
    edge = {v:{w for w in core if w[0]==v[1] and legal(v[0],v[1],w[1])} for v in core}
    assert sum(map(len,edge.values()))==entry["core_edges"]
    windows = sites = 0
    for s in core:
        for t in edge[s]:
            for u in edge[t]:
                for v in edge[u]:
                    rows = [s[0],t[0],u[0],v[0],v[1]]
                    board = support(rows,width)
                    centers = {p for p in board if p[0] in (1,2,3) and
                               sum(distance(p,q)==1 for q in board)==6}
                    middle = {p for p in board if p[0]==2}
                    assert all(sum(distance(p,q)<=1 for q in centers)==1 for p in middle)
                    windows += 1
                    sites += len(middle)
    assert (windows,sites,0)==(entry["five_row_windows"],entry["occupied_central_sites_examined"],
                               entry["defective_central_sites"])


def square(entry):
    rows = entry["outside_flower_class"][0]["rows_top_to_bottom"]
    points = {(r,c) for r,row in enumerate(rows) for c,s in enumerate(row) if s=="1"}
    neighbors = {p:{q for q in points if distance(p,q)==1} for p in points}
    assert Counter(map(len,neighbors.values()))=={3:24}
    reached = {min(points)}
    while True:
        more = reached | set().union(*(neighbors[v] for v in reached))
        if more==reached:
            break
        reached=more
    assert reached==points

    # Center choices are in the 5x5 interior and mutually at distance >= 4.
    interior = list(itertools.product(range(1,6),repeat=2))
    conflicts = [sum(1<<j for j,q in enumerate(interior) if distance(p,q)<=3) for p in interior]
    @lru_cache(None)
    def independent(mask):
        if mask==0:
            return 1
        bit = mask & -mask
        i = bit.bit_length()-1
        return independent(mask^bit)+independent(mask & ~conflicts[i])
    assert independent((1<<25)-1)==147
    assert entry["total_valid"]==147+len(entry["outside_flower_class"])==148


if __name__=="__main__":
    record=json.loads(Path(__file__).with_name("width-certificates.json").read_text())
    assert [q["width"] for q in record["strips"]]==list(range(1,7))
    for entry in record["strips"]:
        strip(entry)
    square(record["square_counterexample"])
    print("Six all-height strip certificates verified. The connected 7x7 witness has 24 degree-three sites.")
