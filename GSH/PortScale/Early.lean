module

public import GSH.Founding.Setup
public import GSH.Mixed.Geom.EarlyScale
public import GSH.Observatory.Width

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces GSH.Fixture
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}
    {e : Fixture.Line C a} {k : Fixture.First e} {P : Area k} {length : Nat}


theorem Setup.earlyAt (ok : Setup μ C clock) (floor : Int) (room : Nat) :
    ∃ e : Fixture.Line C a, Extended e ∧ floor≤e.early.d ∧ (room:Int)*e.scale.δ≤e.early.step := by
  have pos : 0<S.F.N := S.F.toFrame.positive
  let d := max floor (max (10^8*((10000*S.F.N+1)^3)) (100000*S.F.N))
  have lim : 100000*S.F.N≤d := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  have roof : 10^8*((10000*S.F.N+1)^3)≤d :=
    Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have large : d≤100*((100*(d.toNat+1):Nat):Int) := by omega
  obtain ⟨e,at₀,reach,band,width,step⟩ := Fixture.line C a ok.gap ok.pad ok.budget
    (show S.F.N≤10000*S.F.N by omega) (by omega) large
    (max 100000000 ((room:Int)*((100000000000*(d.toNat+1):Nat):Int)))
  refine ⟨e,⟨at₀ ▸ roof,at₀ ▸ lim,reach,?_,by omega⟩,at₀ ▸ Int.le_max_left ..,?_⟩
  · rw [band]
    unfold Fixture.Line.scale
    dsimp
    rw [at₀]
  unfold Fixture.Line.scale
  dsimp
  rw [at₀]
  exact Int.le_trans (Int.le_max_right ..) (Int.le_of_lt step)

theorem Setup.early (ok : Setup μ C clock) (floor : Int) :
    ∃ e : Fixture.Line C a, Extended e ∧ floor≤e.early.d ∧ 5*(e.scale.δ:Int)≤e.early.step :=
  ok.earlyAt floor 5

end
end GSH.Founding

