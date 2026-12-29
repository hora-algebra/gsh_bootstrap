module

public import GSH.PortScale.Early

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

structure Sizes (μ : Products M) (P : Area k) (length : Nat) : Prop where
  extended : Extended e
  fits : Fixture.Fits k e.scale
  width : 500*(e.scale.R:Int)+3*e.early.d≤k.Y
  initial : P.pre=e.scale.δ
  size : P.τ=μ.depth L
  enough : k.cap≤length
  range : 1000*e.scale.δ≤length

theorem Sizes.mature (h : Sizes μ P length) : μ.order≤P.τ := by
  rw [h.size];exact Nat.le_max_left .. 

theorem Setup.prepare (ok : Setup μ C clock) (ex : Extended e) (minLen : Nat) :
    ∃ (k : Fixture.First e) (P : Area k) (length : Nat), Sizes μ P length ∧ minLen≤length := by
  obtain ⟨k,left,right⟩ := firstStep e (500*(e.scale.R:Int)+3*e.early.d)
    (20*(e.scale.δ:Int))
  have ample : 100*e.early.d.toNat≤e.scale.δ := by unfold Fixture.Line.scale;dsimp;omega
  have room : 4*(e.scale.δ:Int)+e.early.d≤k.Z := by omega
  let P : Area k := ⟨e.scale.δ,μ.depth L,ample,room,
    Nat.le_max_right ..,from_pad _ ok.products e⟩
  refine ⟨k,P,max minLen (max k.cap (1000*e.scale.δ)),⟨ex,right,left,rfl,rfl,?_,?_⟩,
    Nat.le_max_left ..⟩ <;> omega

end
end GSH.Founding

