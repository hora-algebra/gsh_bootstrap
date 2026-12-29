module

public import GSH.Reservoir.Bits

@[expose] public section

/-!
There is only one nonordinary transfer: the carry into
the passive digits uses B=N H−1. Its magnitude is at most
three, and its return to the active digits therefore costs
at most five units, including the original bottom error.
-/
set_option autoImplicit false
namespace GSH.Reservoir
variable {a b x y z i j u v k t r δ : Int}
variable {s : Sizes} {f g m : Form}

theorem spill (l : f.Range s) (r : g.Range s) (lo : -2≤δ) (hi : δ≤2) :
    -3≤(f.low s+g.low s+δ)/s.B ∧ (f.low s+g.low s+δ)/s.B≤3 := by
  have := s.highB
  have := l.low
  have := r.low
  constructor
  · rw [Int.le_ediv_iff_mul_le s.bp];omega
  · rw [Int.ediv_le_iff_le_mul s.bp];omega

theorem through (l : f.Range s) (r : g.Range s)
    (h : Close s.order 2 (f.enc s+g.enc s) z) :
    Close s.N 5 (f.base s+g.base s) (s.core z) ∧
    Close s.cap 3 (f.high s+g.high s) (s.upper z) := by
  obtain ⟨e,lo,hi,u⟩ := h
  have w : f.enc s+g.enc s+e =
      f.low s+g.low s+e+s.B*(f.high s+g.high s) := by
    rw [Form.enc,Form.enc,Int.mul_add];omega
  rw [w] at u
  obtain ⟨a,b⟩ := Pack.split (K:=s.cap) s.bp u
  rw [Int.add_mul_emod_self_left] at a
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.bp),Int.add_comm] at b
  let k := (f.low s+g.low s+e)/s.B
  obtain ⟨p,q⟩ := spill l r lo hi
  refine ⟨⟨e+k,by unfold k;omega,by unfold k;omega,?_⟩,
    ⟨k,p,q,b.trans (Int.emod_emod _ s.cap).symm⟩⟩
  have m : (f.low s+g.low s+e)%s.B+s.B*k=f.low s+g.low s+e :=
    Int.emod_add_mul_ediv ..
  rw [a] at m
  have d : f.base s+g.base s+(e+k)=s.bottom z+s.N*(s.H*k-f.trunc-g.trunc) := by
    rw [show s.B*k=s.N*(s.H*k)-k by rw [Sizes.B,Int.sub_mul,Int.one_mul,Int.mul_assoc]] at m
    unfold Form.low at m
    rw [Sizes.bottom,Int.mul_sub,Int.mul_sub]
    omega
  rw [d,Int.add_mul_emod_self_left,Sizes.core,Int.emod_emod]

theorem travel (l : f.Range s) (r : g.Range s) (h : Close s.order 2 (f.enc s+g.enc s) z) :
    Close s.A 5 (f.active+g.active) (s.dec z).active ∧
    Close s.R 5 (f.supp+g.supp) (s.dec z).supp ∧
    Close s.P 3 (f.passive+g.passive) (s.dec z).passive := by
  obtain ⟨a,b⟩ := through l r h
  have t : Close s.rest 5 (f.rest s+g.rest s) (s.stripe z) :=
    (below s.gp (by decide) l.addr r.addr a).2
  have u := below (b:=s.R) s.ap (by decide) l.active r.active t
  exact ⟨u.1,u.2,(below (b:=100) s.pp (by decide) l.passive r.passive b).1⟩

end GSH.Reservoir

