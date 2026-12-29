module

public import GSH.Mixed.Aligned

@[expose] public section

/-!
Causality and regularity for a complete episode calculation.
The induction uses first payments only, so a proposed off-orbit
change is never assumed to preserve tests on the abandoned route.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Agenda
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D K U V J : Type} {d L : Nat} {p : Param} {T : Action α M V}
variable (G : Agenda T p D K U J d)
variable {q r : Entry p.L K U} {w t x y z : Geom.Tape α M D d}
  {b i : Nat} {v : GSH.Pay.Answer K U}

def matched (L : Nat) (x y z : Geom.Tape α M D d) (q r : Entry p.L K U) :=
  q=r ∧ (y=z ∨ ∃ w, G.Born L w (x++y) q ∧ G.Born L w (x++z) q ∧
    G.Quiet q (x++y) (x.length+1) ∧ G.Quiet q (x++z) (x.length+1))

def parallel (L : Nat) (x y z : Geom.Tape α M D d) (q : Entry p.L K U)
    (a b : Stroke (Entry p.L K U) J V) :=
  a.charge=b.charge ∧
  ((a.fresh=none ∧ b.fresh=none ∧ G.matched L x y z q q) ∨
    ∃ m n, a.fresh=some m ∧ b.fresh=some n ∧ G.matched L [] y z m n)

theorem once (x y : Geom.Tape α M D d) (q : Entry p.L K U)
    (a : Stroke (Entry p.L K U) J V) : G.parallel L x y y q a a := by
  cases e : a.fresh with
  | none => exact ⟨rfl,.inl ⟨e,e,rfl,.inl rfl⟩⟩

  | some u => exact ⟨rfl,.inr ⟨u,u,e,e,rfl,.inl rfl⟩⟩

variable {G}

theorem Common.change (h : G.Common L w x y z q) (s : G.Synchronized L)
    (k : G.focus q (x++y) x.length=some (i,v)) :
    G.parallel L x y z q (G.round.step q x y) (G.round.step q x z) := by
  obtain ⟨t,c⟩ := h.transfer s k
  have a := h.ordinary (G.payment.mp k).1
  have b := h.symm.ordinary (G.payment.mp t).1
  have l := Born.application h.left h.first k a
  have r := Born.application h.right h.second t b
  unfold Terminal at a b
  simp only [round,k,t,output,remedy,ite_eq_right a,ite_eq_right b]
  exact ⟨c,.inr ⟨_,_,rfl,rfl,rfl,.inr ⟨w++x,l,r,Quiet.initial G _ _,Quiet.initial G _ _⟩⟩⟩

theorem Common.preserves (h : G.Common L w x y z q) (s : G.Synchronized L) :
    G.parallel L x y z q (G.round.step q x y) (G.round.step q x z) := by
  cases k : G.focus q (x++y) x.length with
  | none =>
    have miss := h.miss s k
    simp only [round,k,miss,output]
    exact ⟨h.idle.trans h.symm.idle.symm,.inl ⟨rfl,rfl,rfl,
      .inr ⟨_,h.left,h.right,h.first.extend k,h.second.extend miss⟩⟩⟩
  | some a => obtain ⟨i,v⟩ := a; exact h.change s k

def paired (s : G.Synchronized L) :
    G.round.Coupled (Segment L) where
  related := G.matched L

  start y z l r :=
    ⟨rfl,.inr ⟨[],Born.start l,Born.start r,Quiet.initial G _ _,Quiet.initial G _ _⟩⟩
  step := by
    intro x y z i j a eq
    obtain ⟨rfl,v⟩ := eq
    by_cases e : y=z
    · subst z;exact G.once _ _ _ _
    obtain ⟨w,l,r,u,b⟩ := v.resolve_left (fun k => e (List.cons.inj k).2)
    have h : G.Common L w (x++[a]) y z i :=
      ⟨by simpa using l,by simpa using r,e,by simp,by simpa using u,by simpa using b⟩
    exact h.preserves s

theorem tests (s : G.Synchronized L) (f : G.Finite) (hu : Listed U) (hk : Listed K)
    (hj : Listed J) (hv : Listed V) (ha : Listed α) (hm : Listed M) (hd : Listed D) :
    (G.round.query (Segment L)).Tests :=
  Round.certified (entry_listed _ hk hu) hj hv (segment_regular ha hm hd L)
    (G.finite_steps f hu hk hv) (paired s)

end
end GSH.Mixed.Hot.Agenda

