"""Render the checkpoint equalities. Their truth is checked by the Lean kernel."""
from pathlib import Path
data = [tuple(map(int,s.split())) for s in Path("endpoints.tsv").read_text().splitlines()]
assert len(data)==1602 and data[0][0]==635 and data[-1]==(839001723,37296024,43046721)
def theorem(i):
    b,r,c = data[i+1]
    a,s,d = data[i+2]
    assert a == b+524288 and a == 140923 + (i+1)*524288
    return f"""set_option maxRecDepth 300000 in
set_option maxHeartbeats 100000000 in
theorem check{i} : run {b} {r} {c} {s} {d} = 1 := by decide +kernel
"""
for batch in range(400):
    seq=range(batch*4, batch*4+4)
    Path(f"Part{batch:03}.lean").write_text(
        "import Raw\n\nnamespace PrimorialReader\n\n"
        +"\n".join(map(theorem,seq))+"\nend PrimorialReader\n")

