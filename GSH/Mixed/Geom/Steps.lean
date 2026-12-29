module

public import GSH.Mixed.Geom.PlainTrace
public import GSH.Mixed.Geom.OrderPanels

@[expose] public section

/-! Each raw letter is a retained letter or belongs to a deleted turn.
Starting at any gap outside deleted interiors one can traverse the
trace by literal steps or by jumping across entire turns. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


variable {l r : List (Run α)} {y : Run α → Prior → D}

namespace Control

def Read (K : Control R) (w : Word α) (t : Tape α M D g.d) (x : Nat) : Prop :=
  K.coord w (x+1)=K.coord w x+1 ∧
    line R.letter (Tape.letters t) (K.coord w x) = line R.letter w x

theorem progress (text : t=K.project w T y) (live : x<w.length) :
    K.Read w t x ∨ ∃ B : Panel K w T t, B.Actual y ∧ B.first≤x ∧ x<B.edge := by
  obtain ⟨l,r,s,lo,b⟩ := (K.run_valid w).locate (show Prior.first.out≤x from Nat.zero_le _)
  cases r with
  | nil => exact Or.inl (plain_trace text s lo live live)
  | cons F r =>
    by_cases early : x<F.input R (K.next w .first l)
    · exact Or.inl (plain_trace text s lo early live)
    obtain ⟨B,h,rfl⟩ := Panel.at_list text s
    have passed : B.first≤x := by rw [Panel.first,h.fromPrior];omega
    have last : x<B.date := by rw [Panel.date,h.fromPrior];exact b _ _ rfl
    by_cases gone : x<B.edge
    · exact Or.inr ⟨B,⟨l,r,h⟩,passed,gone⟩
    have lt := h.retained (x:=x) (by omega) (by omega)
    have gt := h.retained (x:=x+1) (by omega) (by omega)
    have := B.relation
    have ro : B.run.lo≤B.first := Nat.le_trans B.ok.run.offset.1 B.aligned.1.bounds.1
    have rd : B.date≤B.run.hi := Nat.le_trans B.ok.early.2.2.2 B.ok.inner.1
    left
    refine ⟨by omega,?_⟩
    rw [B.literal (by omega) (by omega),B.ok.run.support.letters _ (by omega) (by omega)]
    unfold Panel.phase shift
    congr 1
    omega

end Control

def FreeGap (K : Control R) (w : Word α) (T : Action α M V)
    (y : Run α → Prior → D) (t : Tape α M D g.d) (x : Nat) : Prop :=
  ∀ B : Panel K w T t, B.Actual y → B.first < x → B.edge≤x

namespace Panel.Actual
variable {B : Panel K w T t} (h : B.Actual y)
include h

theorem clear : FreeGap K w T y t B.first ∧ FreeGap K w T y t B.edge := by
  have := B.advance
  have a : B.edge≤B.date := B.ok.early.2.2.1
  constructor
  all_goals
    intro Q k early
    have b : Q.edge≤Q.date := Q.ok.early.2.2.1
    rcases h.order k with rfl|l|r <;> omega

theorem gap (early : B.first≤x) (late : x≤B.edge) : K.coord w x = B.start := by
  obtain ⟨_,_,h⟩ := h
  exact h.gap early late

end Panel.Actual

theorem Control.Read.clear (h : K.Read w t x) (T : Action α M V) (y : Run α → Prior → D) :
    FreeGap K w T y t (x+1) := by
  intro B k first
  by_cases e : B.edge≤x+1
  · exact e
  have := k.gap (x:=x) (by omega) (by omega)
  have := k.gap (x:=x+1) (by omega) (by omega)
  unfold Control.Read at h
  omega

namespace FreeGap

theorem find (text : t=K.project w T y) (bound : x≤Tape.headAt t) :
    ∃ i, FreeGap K w T y t i ∧ i≤w.length ∧ K.coord w i=x := by
  obtain ⟨i,b,e⟩ := Control.find_coord text bound
  by_cases clear : FreeGap K w T y t i
  · exact ⟨i,clear,b,e⟩
  unfold FreeGap at clear
  obtain ⟨B,r⟩ := Classical.not_forall.mp clear
  obtain ⟨k,r⟩ := Classical.not_imp.mp r
  obtain ⟨a,c⟩ := Classical.not_imp.mp r
  have := k.gap (x:=i) (by omega) (by omega)
  have := k.coords
  exact ⟨B.first,k.clear.1,by omega,by omega⟩

theorem advance (text : t=K.project w T y) (clear : FreeGap K w T y t x)
    (live : x<w.length) :
    K.Read w t x ∨ ∃ B : Panel K w T t, B.Actual y ∧ B.first=x ∧ x<B.edge := by
  rcases Control.progress text live with e|⟨B,h,a,b⟩
  · exact Or.inl e
  have := clear B h
  exact Or.inr ⟨B,h,by omega,b⟩

end FreeGap
end
end GSH.Mixed.Geom
