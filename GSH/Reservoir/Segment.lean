module

public import GSH.Reservoir.Travel

@[expose] public section

/-!
Only the supplementary and active coordinates are used at an
angular candidate. Small shifts cannot change these blocks if
the least digit was away from zero. If it was not, the address
test itself prevents all candidates.
-/
set_option autoImplicit false
namespace GSH.Reservoir
variable {a b x y z i j u v k t r δ : Int}
variable {s : Sizes} {f g m : Form}

structure Segment where
  addr : Int
  active : Int
  supp : Int
deriving DecidableEq

def Form.head (f : Form) : Segment := ⟨f.addr,f.active,f.supp⟩

namespace Sizes

def project (s : Sizes) (w : Int) : Segment :=
  ⟨w%s.G,(w%s.N/s.G)%s.A,w%s.N/s.G/s.A⟩

theorem sub (s : Sizes) : s.G∣s.N := Int.dvd_mul_right ..

theorem project_core (s : Sizes) (z : Int) : s.project (s.core z)=(s.dec z).head := by
  simp only [project,core,Int.emod_emod,Int.emod_emod_of_dvd _ s.sub,dec,
    Form.head,stripe]

theorem project_mod (s : Sizes) (h : i%s.N=j%s.N) :
    s.project i=s.project j := by
  have u := Mix.Residues.down h s.sub
  simp only [project,h,u]

theorem project_head (h : f.Box s) : s.project (f.base s)=f.head := by
  have a : f.base s%s.G=f.addr := (access s.gp h.addr _).1
  have b : f.base s/s.G=f.rest s := (access s.gp h.addr _).2
  rw [project,a,Int.emod_eq_of_lt h.base.1 h.base.2,b,
    show f.rest s%s.A=f.active from (access s.ap h.active _).1,
    show f.rest s/s.A=f.supp from (access s.ap h.active _).2];rfl

theorem shifted (h : f.Box s) (lo : -10≤t) (hi : t≤10)
    (a : 20<f.addr) (b : f.addr<s.G-20) :
    s.project (f.base s+t)=⟨f.addr+t,f.active,f.supp⟩ := by
  let g := {f with addr:=f.addr+t}
  have e : g.Box s := {h with addr:=⟨by dsimp [g];omega,by dsimp [g];omega⟩}
  have d : f.base s+t=g.base s := by simp only [Form.base,Form.rest,g];omega
  rw [d,project_head e]
  rfl

theorem near_project (l : f.Range s) (r : g.Range s)
    (h : Close s.N 10 (f.base s+g.base s) z) :
    Close s.G 10 (f.addr+g.addr) (s.project z).addr ∧
    Close s.A 10 (f.active+g.active) (s.project z).active ∧
    Close s.R 10 (f.supp+g.supp) (s.project z).supp := by
  have mh : Close s.N 10 (f.base s+g.base s) (z%s.N) := by
    obtain ⟨u,a,b,c⟩ := h;exact ⟨u,a,b,c.trans (Int.emod_emod ..).symm⟩
  have t : Close s.rest 10 (f.rest s+g.rest s) (z%s.N/s.G) :=
    (below s.gp (by decide) l.addr r.addr mh).2
  exact ⟨(below s.gp (by decide) l.addr r.addr h).1,
    below (b:=s.R) s.ap (by decide) l.active r.active t⟩

end Sizes
end GSH.Reservoir

