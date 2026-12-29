module

public import GSH.Mixed.Geom.FirstPast

@[expose] public section

/-! Moving a common site after replacing a shared prefix by any
other one. Only the price through the cut and two further clock
lengths need be reserved. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}


theorem prepend_past (l : Geom.Tape α M D g.d)
    (past : SamePast t u q) : SamePast (l++t) (l++u) (headAt l+q) := by
  obtain ⟨m,z,z',rfl,rfl,le⟩ := past
  exact ⟨l++m,z,z',(List.append_assoc ..).symm,(List.append_assoc ..).symm,by
    unfold headAt;rw [letters_append,List.length_append];omega⟩

theorem inward_reset (fin : F.Final) (a : WellFormed L t) (b : WellFormed L u)
    (old : WellFormed L l) (new : WellFormed L r)
    (pay : (F.line (l++t)).clock s.δ (headAt l)+(n+2)*s.δ≤
      (F.line (l++t)).clock s.δ x+m*s.δ)
    (far : Inward F (l++t) (l++u) x m) :
    Inward F (r++t) (r++u) (headAt r) n := by
  obtain ⟨q,past,_,before,last,site,hit,price⟩ := far
  rw [Nat.add_mul] at pay
  have late : headAt l<q := Nat.lt_of_not_ge (fun no => by
    have := (F.line (l++t)).ordered s.δ no;omega)
  have room : 2*s.δ≤q-headAt l := by
    have := (F.line (l++t)).at_most s.δ (Nat.le_of_lt late);omega
  obtain ⟨z,e,past'⟩ := shared_tail past late
  have eq := List.append_cancel_left e
  subst z
  have now := Carries.full fin (new.append a) (old.append a)
  have then' := Carries.full fin (new.append b) (old.append b)
  have low : headAt l+(q-headAt l)=q := by omega
  obtain ⟨live,yes⟩ := now _ room (by rwa [low]) (by rwa [low])
  obtain ⟨live',yes'⟩ := then' _ room (by rwa [low]) (by rwa [low])
  have paid := now.price (j:=headAt r) (j':=headAt l) (by omega) (Nat.le_refl _) (q-headAt l)
  rw [low] at paid
  exact ⟨_,prepend_past r past',by omega,live,live',yes,yes',by omega⟩

end
end GSH.Joining
