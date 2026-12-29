module

public import GSH.Joining.Cap

@[expose] public section

/-! If the next support lies outside the short range of the last
output and alignment, the first input sees neither of them. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Dispatch
variable {B₀ : Board K H Y g.d} {θ : Nat}
open GSH.Sites
variable {G G' : Run A} {l m r l' r' : List (Run A)}
  {v v' : Tape A M Y g.d} {p₁ p₂ : Prior} {U : Panel W w T t}

theorem gap (bank : Bank W w a)
    (split : BankSplit a (W.runs w) l r)
    (_cap : Ceiling a i (W.next w .first l)) (limit : i≤curb g)
    (far : ∀ G∈r, a+i+4*g.d<G.lo) :
    Control.inGap R w (W.next w .first l) (a+i) r := by
  cases r with
  | nil =>
    change a+i<w.length
    have := bank.wide
    have := g.positive
    have := allowances g
    omega
  | cons G r =>
    change a+i<G.input R (W.next w .first l)
    have := far G List.mem_cons_self
    have := split.valid.ready.run.offset
    exact Nat.lt_of_lt_of_le (by omega) split.valid.ready.port_trims.1

theorem before (h : LitSuffix T W w a o t) (split : BankSplit a (W.runs w) l r)
    (cap : Ceiling a i (W.next w .first l)) (limit : i≤curb g)
    (far : ∀ G∈r, a+i+4*g.d<G.lo) :
    ∃ v, t=v++W.collar w T o (W.next w .first l) (a+i) r ∧
        headAt v=W.coord w a+i ∧ WellFormed (80*g.base) v ∧
        WellFormed (80*g.base) (W.collar w T o (W.next w .first l) (a+i) r) := by
  have valid := W.run_valid w
  rw [split.append] at valid
  have inside := gap h.bank split cap limit far
  have := allowances g
  have live : a+i≤w.length := by have := h.bank.wide;omega
  refine ⟨W.interval w T o .first l (a+i),?_,?_,valid.split.1.interval_syntax T o,?_⟩
  · rw [h.text,Control.project,split.append,Control.interval_append,
      valid.split.2.collar cap.1 inside,←List.append_assoc]
    rfl
  · rw [←h.fix (by omega)]
    have len := valid.split.1.stream_length T o
    have e := W.coord_add w (a+i)
    have early := cap.1
    rw [split.append,W.drift_append,valid.split.1.drift_loss early,
      valid.split.2.gap_drift inside (by omega),Nat.add_zero] at e
    rw [Control.interval,headAt,letters_append,List.length_append,letters_plain,
      part_length w live]
    simp only [Prior.first,Nat.zero_add] at *
    omega
  cases r with
  | nil => exact WellFormed.plain _
  | cons G r =>
    rw [Control.collar,List.append_assoc]
    exact (WellFormed.plain _).append (.frame split.valid.ready.admissible
      (split.valid.rest.interval_syntax T o))
end
end GSH.Joining
