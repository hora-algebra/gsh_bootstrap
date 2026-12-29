module

public import GSH.Founding.Readings

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}

open Geom GSH.Recall GSH.Survey
variable {g : RawScale} {R : Raw A g} {s : GSH.Sites.Scale}
    {Y : Type} {code : Code A M} {length cap len b q i r m : Nat}
    {F : Almanac T R s code length Y}
    {t : Tape A M Y g.d} {E₀ : Terminal.Early L C} {z : Int}

open GSH.Periods

def transmit (x : Periods.Sample A M X s g) :
    Periods.Sample A M X s (basic g.d g.positive) :=
  ⟨x.seed,x.file⟩

def receive (g : RawScale) (x : Periods.Sample A M X s (basic g.d g.positive)) :
    Periods.Sample A M X s g :=
  ⟨x.seed,x.file⟩

theorem transmit_selected {v : Input A M X s g} {x : Periods.Sample A M X s g}
    (h : Periods.select v b len=some x) :
    Eligible (convertInput v) b len (transmit x) := by
  have k := Periods.selected h
  exact ⟨k.start,k.found,k.length,k.least⟩

theorem receive_selected {v : Input A M X s g} {x}
    (h : Periods.select (convertInput v) b len=some x) :
    Eligible v b len (receive g x) := by
  have k := Periods.selected h
  exact ⟨k.start,k.found,k.length,k.least⟩

theorem select_picks {v : Input A M X s g} {x : Periods.Sample A M X s g}
    (h : Eligible v b len x) : ∃ y, Periods.select v b len=some y := by
  rw [Periods.select, dite_eq_left (show ∃ d, Eligible v b len d from ⟨_,h⟩)]
  exact ⟨_,rfl⟩

theorem agree_samples {J : Reading F X} {x y}
    (fit : g.d≤m) (long : 2*g.d≤len)
    (f : Eligible (J.input m cap z t i) b len x) (k : Eligible (J.input m cap z t i) b len y) :
    x=y := by
  obtain ⟨rx,fx,px,ax,_⟩ := detected f fit
  obtain ⟨ry,fy,py,ay,_⟩ := detected k fit
  obtain ⟨_,period,rfl⟩ := px.unique py long
  exact Periods.Sample.same (f.start.trans k.start.symm) period
    (by rw [ax,ay,period])

theorem same_select {J : Reading F X}
    (fit : g.d≤m) (long : 2*g.d≤len) :
    (Periods.select (convertInput (J.input m cap z t i)) b len).map (receive g) =
    Periods.select (J.input m cap z t i) b len := by
  cases h : Periods.select (convertInput (J.input m cap z t i)) b len with
  | none =>
    cases u : Periods.select (J.input m cap z t i) b len with
    | none => rfl
    | some y =>
      obtain ⟨_,v⟩ := select_picks (transmit_selected u)
      rw [h] at v
      contradiction
  | some x =>
    have v := receive_selected h
    obtain ⟨y,u⟩ := select_picks v
    rw [u]
    exact congrArg some (agree_samples fit long v (Periods.selected u))

end
end GSH.Founding
