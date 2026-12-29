module

public import GSH.Mixed.Shots

@[expose] public section

/-!
Construction of a page request. The action and its bounded
history are obtained at the actual target. Maturity never
requires looking beyond that target.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Pay (Goal Limits Offer)
variable {P Q : Line} {i j k a q r m δ : Nat} {t : Tape α M D d}

open GSH.Mixed.PacketSpec
variable {p : Param} {T : Action α M V}

open Journal Almanac
variable {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D}
    {x y z u : Tape α M D g.d} {w : Journal α M D g.d}
    {o : Ticket p M V}

variable {S : Shots (Symbol α M D g.d) p M V}
    {d₀ d₁ : Bid p M V}

variable {K Y : Type}

structure Author (A : Type) (p : Param) (M V K Y : Type) where
  decide : List A → Nat → Bid p M V → Pay.Offer K Y
  finite : ∀ d, Pos (fun x j => decide x j d)
  mode : ∀ {x j d}, (decide x j d).command.mode=d.plan.mode
  blank : Hot.Request K Y V
  inert : ¬blank.valid
  missed : blank.pos=0

namespace Shots
variable (S F w)
variable (A : Author (Symbol α M D g.d) p M V K Y)
variable (m : Nat)

def ready (x : Tape α M D g.d) (i j : Nat) (v : Bid p M V) :=
  v.plan.mode=Pay.Mode.terminalV ∨ i=0 ∨
    block (F.changed (attach w x)) (point w x (i-1))+m≤
      block (F.changed (attach w x)) (point w x j)

def report (x : Tape α M D g.d) (i j : Nat) (v : Bid p M V) : Hot.Request K Y V :=
  ⟨ready F w m x i j v,j,v.plan.aim.general,decide (v.plan.mode=Pay.Mode.terminalV),
    A.decide x j v,v.amount⟩

def request (x : Tape α M D g.d) (i : Nat) : Hot.Request K Y V :=
  if h : ∃ r : Nat × Bid p M V, S.Submitted F w x i r.1 r.2 then
    report F w A m x i h.choose.1 h.choose.2
  else A.blank

variable {S F w m A}
variable {AA : Author (Symbol α M D g.d) p M V K Y}

theorem Submitted.writes (h : S.Submitted F w x i j d₀) :
    S.request F w AA m x i=report F w AA m x i j d₀ := by
  unfold request
  split
  · next k =>
    obtain ⟨r,g⟩ := Submitted.eq k.choose_spec h
    rw [r,g]
  next bad => exact (bad ⟨(j,d₀),h⟩).elim

theorem requested (v : (S.request F w AA m x i).valid) :
    ∃ d, S.Submitted F w x i (S.request F w AA m x i).pos d ∧
      ready F w m x i (S.request F w AA m x i).pos d := by
  unfold request at v ⊢
  split at v
  · next yes =>
    rw [dite_eq_left yes]
    exact ⟨_,yes.choose_spec,v⟩
  exact (AA.inert v).elim

theorem destination (k : j≠0) :
    (S.request F w AA m x i).pos=j ↔ ∃ v, S.submitted F w x i j=some v := by
  constructor
  · unfold request
    split
    · next yes =>
      intro h
      rw [←h]
      exact ⟨_,exact.mpr yes.choose_spec⟩
    rw [AA.missed]
    exact fun e => (k e.symm).elim
  rintro ⟨v,h⟩
  rw [(exact.mp h).writes]
  rfl

theorem inside (S : Shots (Symbol α M D g.d) p M V) (F : Almanac T R s C L D) (w) (AA : Author (Symbol α M D g.d) p M V K Y)
    (m : Nat) (x : Tape α M D g.d) (i : Nat) :
    (S.request F w AA m x i).pos≤x.length := by
  unfold request
  split
  · next yes => exact (Submitted.bounds yes.choose_spec).2
  rw [AA.missed];exact Nat.zero_le _

theorem no_later : (S.request F w AA m x i).pos=0 ↔
    ¬∃ j, i-1≤j ∧ j≤x.length ∧ 0<j ∧ S.submitted F w x i j≠none := by
  constructor
  · rintro e ⟨j,_,_,lt,no⟩
    cases k : S.submitted F w x i j with
    | none => exact no k
    | some p =>
      have := (destination (AA:=AA) (m:=m) (Nat.ne_of_gt lt)).mpr
        (show ∃v, S.submitted F w x i j=some v from ⟨_,k⟩)
      omega
  intro h
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_not_gt
  intro p
  obtain ⟨v,k⟩ := (destination (Nat.ne_of_gt p)).mp rfl
  have y := (exact.mp k).bounds
  exact h ⟨_,y.1,y.2,p,by simp [k]⟩

end Shots
end
end GSH.Mixed.Cold
