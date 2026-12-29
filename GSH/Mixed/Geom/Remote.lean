module

public import GSH.Mixed.Geom.Collar

@[expose] public section

/-! If no visible support is near the cut then a full
common tape starts at the end of the cutoff window. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}


def Remote (K : Control R) (w : Word α) (a : Nat) :=
  ∀ F : Run α, F.Yes R w (2*K.pre) → a<F.lo → a+inward g<F.lo

theorem Remote.congr (h : Remote K w a) (u : Slide R w w' a b) :
    Remote K w' b := by
  intro G yes lo
  obtain ⟨F,f,ok,late⟩ := u.symm.moves yes lo
  have := f.left
  have := h F ok late
  omega

namespace BankSplit
variable (h : BankSplit a (K.runs w) l r)
include h

theorem capped (bank : Bank K w a) : Capped g a (K.next w .first l) :=
  h.first bank (K.run_valid w) (fun _ e => (K.mem_runs w).mp e)

theorem valid : K.Valid w (K.next w .first l) r := by
  have main := K.run_valid w
  rw [h.append] at main
  exact main.split.2

theorem spread (far : Remote K w a) :
    ∀ F∈r, a+inward g<F.lo := by
  intro F mem
  obtain ⟨yes,lo⟩ := (h.actual rfl).mp mem
  exact far F yes lo

theorem clipped (bank : Bank K w a) (far : Remote K w a) (text : t=K.project w T y) :
    ∃ u, t=u++K.collar w T y (K.next w .first l) (a+curb g) r ∧
        headAt u=K.coord w (a+curb g) := by
  have := bank.wide
  have := allowances g
  apply Control.collar_split text h.append (h.capped bank).1 _ (by omega)
  cases r with
  | nil =>
    change a+curb g<w.length
    have := g.positive
    omega
  | cons F r =>
    have yes := ((h.actual rfl).mp (List.mem_cons_self (a:=F))).1
    have := h.spread far F List.mem_cons_self
    have := yes.offset
    have := g.positive
    change a+curb g<F.input R (K.next w .first l)
    exact Nat.lt_of_lt_of_le (by omega) h.valid.ready.port_trims.1

end BankSplit

namespace Opposite
variable (h : Opposite K w w' a b)
include h

theorem remote (far : Remote K w a) (text : t=K.project w T y)
    (text' : t'=K.project w' T y') (values : Copies K w w' a b y y') :
    ∃ l r z, t=l++z ∧ t'=r++z ∧ headAt l=K.coord w (a+curb g) ∧
      headAt r=K.coord w' (b+curb g) := by
  obtain ⟨l,r,s⟩ := BankSplit.exists_split a (K.runs_sorted w)
  obtain ⟨l',r',s'⟩ := BankSplit.exists_split b (K.runs_sorted w')
  have batch : Batch K w w' a b r r' := Batch.guide (i:=0) h.slide
    (s.right (K.runs_sorted w)) (s'.right (K.runs_sorted w'))
    (fun _ => s.actual rfl) (fun _ => s'.actual rfl)
  obtain ⟨U,e,i⟩ := s.clipped h.left far text
  obtain ⟨Z,f,j⟩ := s'.clipped h.right (far.congr h.slide) text'
  have eq := batch.collar h.slide values (.inr ⟨s.capped h.left,s'.capped h.right⟩)
    (s.spread far) s.valid T
  rw [eq] at e
  exact ⟨U,Z,_,e,f,i,j⟩

end Opposite
end
end GSH.Mixed.Geom
