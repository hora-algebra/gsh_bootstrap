module

public import GSH.Mixed.Geom.Relax

@[expose] public section

/-! Split any sorted prefix into hidden and strict
supports. This split is at starts, not at outputs. -/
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


structure BankSplit (a : Nat) (l m r : List (Run α)) : Prop where
  append : l=m++r
  old : ∀ F∈m, F.lo≤a
  future : ∀ F∈r, a<F.lo

namespace BankSplit

theorem exists_split (a : Nat) (h : l.Pairwise Run.Before) :
    ∃ m r, BankSplit a l m r := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons F l ih =>
    obtain ⟨prior,sorted⟩ := List.pairwise_cons.mp h
    by_cases earlier : F.lo≤a
    · obtain ⟨m,r,e⟩ := ih sorted
      refine ⟨F::m,r,by rw [e.append];rfl,?_,e.future⟩
      intro G y
      rcases List.mem_cons.mp y with rfl|yes
      · exact earlier
      exact e.old _ yes
    refine ⟨[],F::l,rfl,by simp,?_⟩
    intro G y
    rcases List.mem_cons.mp y with rfl|yes
    · omega
    exact Nat.lt_trans (Nat.lt_of_not_ge earlier) (prior _ yes)

variable (h : BankSplit a l m r)
include h

theorem mem : F∈r ↔ F∈l ∧ a<F.lo := by
  rw [h.append,List.mem_append]
  exact ⟨fun v => ⟨Or.inr v,h.future F v⟩,fun v =>
    v.1.resolve_left (fun e => Nat.not_lt_of_ge (h.old F e) v.2)⟩

theorem right (sorted : l.Pairwise Run.Before) : r.Pairwise Run.Before := by
  rw [h.append] at sorted
  exact (List.pairwise_append.mp sorted).2.1

theorem first (bank : Bank K w a) (valid : K.Valid w .first l)
    (yes : ∀ F∈l, F.Yes R w (2*K.pre)) :
    Capped g a (K.next w .first m) := by
  rw [h.append] at valid yes
  exact bank.capped m valid.split.1 (fun F v =>
    ⟨yes _ (List.mem_append_left _ v),h.old _ v⟩)

theorem actual (text : K.runs w=l) :
    F∈r ↔ F.Yes R w (2*K.pre) ∧ a<F.lo := by
  rw [h.mem,←text,K.mem_runs]

theorem suffix (text : K.runs w=l++G::l') :
    F∈r ↔ F.Yes R w (2*K.pre) ∧ F.lo<G.lo ∧ a<F.lo := by
  rw [h.mem,Control.earlier_iff text,Run.Before,and_assoc]

end BankSplit
end
end GSH.Mixed.Geom
