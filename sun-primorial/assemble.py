"""Join the independently kernel-checked interval equalities in increasing order."""
from pathlib import Path

data = [tuple(map(int,s.split())) for s in Path("endpoints.tsv").read_text().splitlines()]
assert len(data)==1602
def chain(groups=80):
    imports="import State\n" + "".join(f"import Part{i:03}\n" for i in range(groups*5))
    pre=imports+"""
namespace PrimorialReader

theorem advance' {b r c s d : ℕ} (cert : run b r c s d = 1) (init : State b r c)
    (bounds : 29000 < b ∧ Odd b ∧ b+524288 ≤ 29001^2) : State (b+524288) s d :=
  advance b r c s d bounds.1 bounds.2.1 bounds.2.2 cert init

"""
    def state(i):
        return "State " + " ".join(map(str, data[i+1]))
    for group in range(groups):
        st=20*group
        pre+=f"theorem series{group} (h : {state(st)}) : {state(st+20)} := by\n"
        for i in range(st,st+20):
            pre+=f"  have h := advance' check{i} h (by decide)\n"
        pre+="  exact h\n\n"
    pre+=f"theorem assembled (h : {state(0)}) : {state(20*groups)} := by\n"
    for i in range(groups):
        pre+=f"  have h := series{i} h\n"
    pre+="  exact h\n\nend PrimorialReader\n"
    return pre
Path("Join.lean").write_text(chain())

