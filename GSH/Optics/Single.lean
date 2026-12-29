module

public import GSH.Optics.Sides

@[expose] public section

/-!
Complete single-arm certificates at arbitrary true counts.
For the signed exceptional left value -1 the name remains
correct and there is no claim of a nonnegative position.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

namespace Reading
open Machine
variable (f : Defaults D M V) (b : Nat) (q : Int) (t : Aux)

theorem y_picture (cnt : N.Contact m z (.long l) tgt)
    (h : N.name l.tag=.inl (α,β)) (no : tgt.inc=none) :
    ∃ a j, k.lens.picture tgt.age a j ∧
    (direct N m).payload b q f t=
      ⟨α,f.right,some (k.lens.display b q a j),none,none,t⟩ := by
  refine ⟨_,_,left_picture cnt h no,?_⟩
  rw [payload,suffix,prefixAge,fromLabel,from_left cnt h no];rfl

theorem x_short (cnt : N.Contact m z (.short x) (.long w))
    (h : N.name w.tag=.inl (α,β)) (pos : 0≤x) :
    ∃ j, k.lens.picture x (some x) j ∧
    (direct N m).payload b q f t=
      ⟨f.left,β.1,none,some (k.lens.display b q (some x) j),none,t⟩ := by
  have g := shallow_picture cnt h pos
  obtain ⟨p,u⟩ := front cnt h
  rw [p] at g
  refine ⟨_,g,?_⟩
  rw [payload,suffix,prefixAge,fromLabel,from_right cnt h rfl]
  change Incidence.Record.mk _ _ _
    (if (direct N m).signed=some (-1) ∨
      ((direct N m).signed=none ∧ (direct N m).issued=none) then none else some _) ((direct N m).issued.map _) _=_
  rw [ite_eq_right (by rw [p];rintro (d|⟨d,_⟩);have := Option.some.inj d;omega;cases d),p,u]
  rfl


theorem x_overlap (cnt : N.Contact m z (.short (-1)) (.long w))
    (h : N.name w.tag=.inl (α,β)) :
    (direct N m).payload b q f t=⟨f.left,β.1,none,none,none,t⟩ := by
  obtain ⟨p,u⟩ := front cnt h
  simp only [payload,suffix,prefixAge,fromLabel,from_right cnt h rfl,p,u]
  rfl

theorem x_long (cnt : N.Contact m z (.long l) (.long w))
    (u : N.name l.tag=.inr γ) (h : N.name w.tag=.inl (α,β)) :
    ∃ j, k.lens.picture (l.face.age N.s) none j ∧
    (direct N m).payload b q f t=
      ⟨f.left,β.1,none,some (k.lens.display b q none j),some (origin b γ),t⟩ := by
  have g := deep_picture cnt u h
  obtain ⟨p,v⟩ := deep cnt u h
  rw [p] at g
  refine ⟨_,g,?_⟩
  have no : (Sender.long l).inc=none := by rw [Sender.inc,u];rfl
  simp only [payload,suffix,prefixAge,fromLabel,from_right cnt h no,p,v]
  rfl

end Reading
end
end GSH.Fixture

