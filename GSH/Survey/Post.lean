module

public import GSH.Survey.Departure

@[expose] public section

/-! Deciding the suppression of a terminal instruction by the
presence of a compulsory center close to the break. -/
set_option autoImplicit false
namespace GSH.Survey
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
open GSH.Sites
variable {W : Timeline T R s C L Y}

def blocked (_F : Almanac T R s C L Y) (t : Tape A M Y g.d) (r : Nat) :=
  ∃ c, Tape.WellFormed L t ∧ Tape.compulsory T R s t c ∧ c≤r+10*s.g ∧ r≤c+10*s.g

theorem checked (F : Almanac T R s C L Y) : Probe (blocked F) := by
  let f := Probe.compulsory T R F.space F.ha F.hm F.hd
  have y := Probe.somewhere (p:=fun t r l => l≤r+10*s.g ∧ Tape.WellFormed L t ∧
    Tape.compulsory T R s t (r+10*s.g-l)) (20*s.g) (fun l _ =>
      ((Probe.minimum l).two (f.sub l) And).add (10*s.g))
  apply y.iff
  intro t r
  constructor
  · rintro ⟨l,_,_,h,a⟩
    exact ⟨_,h,a,by omega,by omega⟩
  rintro ⟨c,h,x,l,u⟩
  refine ⟨r+10*s.g-c,by omega,by omega,h,?_⟩
  rwa [show r+10*s.g-(r+10*s.g-c)=c by omega]

theorem immediate (trial : Trial s W.observed W.stop i r)
    (visit : W.line.site i) (live : W.line.next i<W.stop) :
    r+s.δ≤W.line.next i+10*s.R ∧
    (W.line.next i≤r+s.δ+4*s.R → Suppress W.ends r (W.line.next i)) := by
  have old := (W.site _).mp visit
  have after := W.line.next_adv i
  have inside : i<W.line.bound := Nat.lt_trans after live
  have form : W.line.next i=W.line.ordinary i ∨ W.line.next i=W.line.force i := by
    rw [Line.next,ite_eq_left inside]
    omega
  have := W.space.facts
  have := W.space.large
  have := W.space.room
  rcases form with e|e
  · rw [e] at live ⊢
    have step : r+s.δ≤W.line.probe i+10*s.R ∧ W.line.probe i+5*s.δ≤W.line.ordinary i :=
      W.ends.ordinary_front W.signals trial live
    exact ⟨by omega,fun _ => by omega⟩
  have pos : IsFirst W.line.post W.stop (i+1) (W.line.force i) := search _ _ _
  rw [e] at live after ⊢
  obtain ⟨c,y,k⟩ := (W.post _).mp (pos.yes live)
  rw [k] at live after ⊢
  have late := W.ends.already W.signals y old after trial
  have gap := W.ends.close _ (W.chart.designated _ y)
  unfold place at live after
  refine ⟨by unfold place;omega,fun f => ?_⟩
  unfold place at f
  exact ⟨c,y,by unfold place;omega,W.ends.same_break W.signals W.space.large
    y old after live trial (by omega),rfl⟩

end
end GSH.Survey
