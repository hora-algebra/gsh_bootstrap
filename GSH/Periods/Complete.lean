module

public import GSH.Periods.Probe

@[expose] public section

/-! No arbitrariness in the chosen break. If a sufficiently
long primitive phase is present, it is selected. -/
set_option autoImplicit false
namespace GSH.Periods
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
open Survey Mix.Period
variable {X : Type} {f f' : High.Line A} {j' b' q' r' len cap : Nat} {m : Int}
variable {J : Survey.Reading F X} {input : Input A M X s g}
variable {d₀ d₁ : Sample A M X s g}

theorem Match.unique (u : Match T R t i b len q r f)
    (v : Match T R t i b len q' r' f') (long : 2*g.d≤len) : f=f' ∧ q=q' ∧ r=r' := by
  have := u.run.run.small; have := v.run.run.small
  have := u.long;have := v.long
  exact u.run.same v.run (by omega)

theorem Eligible.exists_of (w : Match T R t i b len q r f)
    (near : b≤s.R) (wide : b+len≤cap) (fit : g.d≤n) :
    ∃ d, Eligible (J.input n cap m t i) b len d := by
  have := w.run.positive
  have := w.run.run.small
  have := w.long
  let y : Seed s g := (⟨b,by omega⟩,⟨q-1,by omega⟩)
  let v : Sample A M X s g := ⟨y,J.item n cap m b q t i r⟩
  have k : v.pitch=q := Nat.sub_add_cancel (by omega)
  refine ⟨v,rfl,?_,?_,?_⟩
  · change J.report n cap m b v.pitch t i=some (J.item n cap m b q t i r)
    rw [k]
    exact J.found n cap m (w.run.departure rfl)
  · change b+len≤min cap (r-i)
    omega
  rw [Sample.old,k]
  change Least q (phase T R t r q n)
  rw [recovered w.run (by omega)]
  exact shifted_least w.run.run.least _

theorem Match.selected (u : Match T R t i b len q r f) (long : 2*g.d≤len)
    (near : b≤s.R) (wide : b+len≤cap) (fit : g.d≤n) :
    ∃ d, select (J.input n cap m t i) b len=some d ∧
      d.fromSite=b ∧ d.pitch=q ∧ d.file=J.item n cap m b q t i r ∧
      d.old=High.shift f r := by
  have e := Eligible.exists_of (J:=J) (m:=m) u near wide fit
  let v := e.choose
  have k : Eligible (J.input n cap m t i) b len v := e.choose_spec
  obtain ⟨r',f',p,h,l⟩ := detected k fit
  obtain ⟨rfl,rfl,rfl⟩ := u.unique p long
  exact ⟨v,by rw [select,dite_eq_left e],k.start,rfl,h,l⟩

theorem absent (fit : g.d≤n) (no : ∀ q r f, ¬Match T R t i b len q r f) :
    select (J.input n cap m t i) b len=none := by
  unfold select
  split
  next h =>
    obtain ⟨_,_,p,_⟩ := detected h.choose_spec fit
    exact (no _ _ _ p).elim
  rfl

end
end GSH.Periods
