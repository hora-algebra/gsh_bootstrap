module

public import GSH.Mixed.ReverseRank

@[expose] public section

/-!
One possible shortened edge is enough for the entering
history. A name specifies its destination if it is not the
last arrival. The start and this destination determine the
entire history by enumeration of ordinary steps.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Mixed.PacketSpec
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r m n δ : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}
    {p : Param} {P Q : Line} {a : Rank p}
    {good : Tape α M D d → Prop} {Y : Tape α M D d → Line}

namespace Progression
variable (H : Progression good Y δ)
include H

theorem strictBefore (n : Nat) :
    Arc (fun t i j => good t ∧ Alive (Y t) i ∧ Alive (Y t) j ∧
      n<(Y t).earlier i j) := by
  apply (H.live.current.right.two ((H.visit n).between Arc.positive) And).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨g,v⟩,_,_,_,⟨_,u,_,rfl⟩,e⟩
    exact ⟨g,u,v,(Y t).lt_earlier.mpr e⟩
  rintro ⟨g,u,v,e⟩
  have lt := (Y t).lt_earlier.mp e
  have l : i≤(Y t).chart.step i n := (Y t).chart.order_time (Nat.zero_le _) i
  exact ⟨⟨g,v⟩,_,l,Nat.le_of_lt lt,⟨g,u,Nat.lt_trans lt v.1,rfl⟩,lt⟩

theorem firstRun (n : Nat) :
    Arc (fun t i j => good t ∧ Alive (Y t) i ∧ Alive (Y t) j ∧
      (Y t).earlier i j=n+1) := by
  apply ((H.strictBefore n).two (H.strictBefore (n+1)) (fun a b => a ∧ ¬b)).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨g,u,v,l⟩,no⟩
    have e : ¬n+1<(Y t).earlier i j := fun k => no ⟨g,u,v,k⟩
    exact ⟨g,u,v,by omega⟩
  rintro ⟨g,u,v,e⟩
  exact ⟨⟨g,u,v,by omega⟩,fun ⟨_,_,_,h⟩ => by omega⟩

end Progression

def earlierName (h : Recent p) (k : Nat) :=
  if e : k<p.hist then h ⟨k,e⟩ else none

def Intro (P : Line) (δ : Nat) (h : Recent p) (i q : Nat) :=
  ∃ a, earlierName h 0=some a ∧ NamedPast P δ i q a

def Restart (P : Line) (δ : Nat) (h : Recent p) (j q : Nat) :=
  match earlierName h 1 with
  | none => j=q ∧ Alive P q
  | some b => NamedPast P δ j q b

theorem Intro.unique {h : Recent p} (e : Intro P δ h i q) (u : Intro P δ h j q) : i=j := by
  obtain ⟨a,r,w⟩ := e
  obtain ⟨b,r',w'⟩ := u
  rw [r] at r'
  obtain rfl := Option.some.inj r'
  exact w.unique w'

theorem Restart.unique {h : Recent p} (e : Restart P δ h i q)
    (u : Restart P δ h j q) : i=j := by
  unfold Restart at e u
  split at e
  · next v => rw [v] at u;exact e.1.trans u.1.symm
  next v => rw [v] at u;exact e.unique u

theorem Intro.transfer {h : Recent p} (e : Intro P δ h i q) (k : P.Exposed Q q) :
    Intro Q δ h i q := by
  obtain ⟨a,r,w⟩ := e
  exact ⟨a,r,w.transfer k⟩

theorem Restart.transfer {h : Recent p} (e : Restart P δ h i q)
    (k : P.Exposed Q q) : Restart Q δ h i q := by
  unfold Restart at e ⊢
  split at e
  · next v =>
    exact ⟨e.1,k.other,(k.same _ (Nat.le_refl _)).symm.trans e.2.2⟩
  next => exact e.transfer k

theorem Timing.intro_arc (H : Timing good Y) (δ : Nat) (h : Recent p) :
    Arc (fun t i q => good t ∧ Intro (Y t) δ h i q) := by
  cases e : earlierName h 0 with
  | none =>
    apply (Arc.positive.map (fun _ => False)).iff
    intro t i q _ _;simp [Intro,e]
  | some a =>
    apply (H.namedPast δ a).iff
    intro t i q _ _;simp [Intro,e]

theorem Timing.restart_arc (H : Timing good Y) (δ : Nat) (h : Recent p) :
    Arc (fun t j q => good t ∧ Restart (Y t) δ h j q) := by
  cases e : earlierName h 1 with
  | none =>
    apply (H.live.current.right.two (Arc.delta 0) And).iff
    intro t i q _ _
    simp only [Restart,e,Nat.add_zero]
    exact ⟨fun ⟨⟨g,b⟩,l⟩ => ⟨g,l,b⟩,fun ⟨g,l,b⟩ => ⟨⟨g,b⟩,l⟩⟩
  | some a =>
    apply (H.namedPast δ a).iff
    intro t i q _ _;simp [Restart,e]

end
end GSH.Mixed.Cold
