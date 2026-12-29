module

public import GSH.Remains.Long
public import GSH.Mix.Residues

@[expose] public section

/-!
The output displacement is exact. Kept powers and deleted
powers are separately comparable. Entries and flags remain
independent, including the right incidence override.
-/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom
variable {A : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {p q : Geom.Plan} {d e j m x y : Nat}

namespace Controls
variable (h : Controls K d p q)
include h

theorem displacement : p.n-p.v K=q.n-q.v K := by
  rw [Geom.Plan.v,Geom.Plan.v,h.flags,h.trim,h.end₁]
  split
  · have := h.end₁;omega
  exact h.preliminary.1

theorem length :
    p.copies K=q.copies K ∨
    (d-6*g.d≤p.copies K ∧ d-6*g.d≤q.copies K) := by
  rcases h.two with ⟨_,_,u⟩|⟨a,b⟩
  · have := h.displacement
    have := h.a.v_bounds
    have := h.b.v_bounds
    have := h.left
    left
    unfold remain at u
    unfold Geom.Plan.copies
    simp only [Geom.Plan.e] at *
    omega
  exact .inr ⟨(plain h.a h.large a).2.2.2,(plain h.b h.large b).2.2.2⟩

theorem modulus (left : m∣g.period) (count : p.n%m=q.n%m) :
    p.copies K%m=q.copies K%m := by
  have a := h.a.split
  have b := h.b.split
  have e : p.i+p.copies K+(p.n-p.v K)+p.del K=p.n := by
    have := h.a.v_bounds;omega
  have f : q.i+q.copies K+(q.n-q.v K)+q.del K=q.n := by
    have := h.b.v_bounds;omega
  have j := Nat.dvd_trans left (p.del_divides K)
  have k := Nat.dvd_trans left (q.del_divides K)
  rw [←e,←f] at count
  obtain ⟨j,e₀⟩ := j
  obtain ⟨k,f₀⟩ := k
  rw [e₀,f₀,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,h.left,h.displacement] at count
  have u := Int.ofNat_inj.mpr count
  simp only [Int.natCast_emod,Int.natCast_add] at u
  have v := Mix.Residues.congr_sub (u:=↑(q.n-q.v K)) u rfl
  rw [Int.add_sub_cancel,Int.add_sub_cancel] at v
  have z := Mix.Residues.congr_sub (u:=↑q.i) v rfl
  rw [Int.add_comm (↑q.i:Int),Int.add_sub_cancel,Int.add_comm (↑q.i:Int),Int.add_sub_cancel] at z
  apply Int.ofNat_inj.mp
  rwa [Int.natCast_emod,Int.natCast_emod]

end Controls
end GSH.Fixture

