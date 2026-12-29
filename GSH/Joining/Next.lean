module

public import GSH.Joining.Cap

@[expose] public section

/-! When the next support may depend on the old alignment, the
first common suffix can instead be taken just after its frame. -/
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

theorem split_panel (act : U.Actual o) :
    WellFormed (80*g.base) (U.left++U.frame.emit) ∧ WellFormed (80*g.base) U.rest := by
  obtain ⟨l,r,h⟩ := act
  refine ⟨WellFormed.append ?_ ?_,?_⟩
  · rw [h.preceding]
    exact h.before.interval_syntax T o
  · simpa only [List.append_nil] using WellFormed.frame U.ready WellFormed.nil
  rw [h.following]
  exact h.rest.interval_syntax T o

theorem through (h : TwinSuffix T W w w' a b o o' t u)
    (wf : WellFormed L t) (wf' : WellFormed L u)
    (small : Pair F t u (W.coord w a) (W.coord w' b) i 43)
    (limit : i≤curb g)
    (act : U.Actual o) (lo : a<U.run.lo)
    (near : U.run.lo≤a+i+4*g.d) :
    Common F t u (W.coord w a) (W.coord w' b) := by
  obtain ⟨Y,there,f⟩ := h.match_panel lo
  have := allowances g
  have size := (h.left.bank.narrow U.ok.run lo (by omega)).2
  have := U.ok.port_trims
  have := U.ok.run.offset
  have date : a≤U.date ∧ U.date≤U.run.hi := by
    have := U.ok.inner
    have := U.ok.early
    unfold Panel.date
    omega
  have := (h.opposite.result f act there).1
  have left : U.stop=W.coord w a+(U.date-a) := by
    rw [←act.coords.2.2,←h.left.fix (by omega),Nat.add_sub_of_le date.1]
  have right : Y.stop=W.coord w' b+(U.date-a) := by
    rw [←there.coords.2.2,←h.right.fix (by omega),show b+(U.date-a)=Y.date by omega]
  have last := Y.text
  rw [←h.opposite.rest f act there h.data] at last
  have low := (viewing (F:=F) h wf wf').advance U.ok.run near (n:=U.date-a)
    (by omega) (by omega) small
  have rate := low.small (n:=U.date-a) (n₂:=100) (by decide) (Nat.le_refl _)
  exact ⟨_,_,_,_,rate.1,rate.2,U.text,last,U.prefix_size.trans left,Y.prefix_size.trans right,
    (split_panel act).1,(split_panel there).1,(split_panel act).2⟩
end
end GSH.Joining
