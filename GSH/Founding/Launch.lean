module

public import GSH.Founding.Forms
public import GSH.Mixed.Geom.EarlyReserve
public import GSH.Vetting.Page
public import GSH.Dispatch.Plans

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

open Geom GSH.Fixture Incidence Hot
variable {e : Fixture.Line C a} {k : Fixture.First e} {P : Area k} {length h : Nat}
    {Z : Type} {b c reserve : Nat} {k₁ : Fixture.First e} {r₁ : Fixture.Level k₁}
    {N : r₁.System Z c} {P₁ : Area k₁}
namespace Place
variable (box : Place μ clock P length) (h : Nat) (r : Paper k)


theorem compiled (limit : Nat) :
    ∃ r, box.Approved h r ∧
      ∃ (φ : Calibration.Phase (box.agenda h r) length μ P)
        (N : φ.System (Vetting.Page U k.cap) 10) (reserve : Nat),
      φ.special ∧ (length:Int)≤φ.stage.W ∧ Windows N box.code reserve limit := by
  obtain ⟨r,v⟩ := box.select h
  have ready := box.ready h r v
  obtain ⟨φ,_,ample,special⟩ := Calibration.Phase.choose
    (k:=k) (s:=e.scale) (b:=k.cap) (box.agenda h r) ready μ P 0 length box.letter
  obtain ⟨N⟩ := φ.compile ready (Vetting.listed U k.cap) 10
  exact ⟨r,v,φ,N,radiusNeeded N box.code limit,special,Int.le_of_lt ample,
    Fixture.windows _ _ (Nat.le_refl _)⟩

end Place

def blank (m : Int) (B : Nat) : Beacon.View m B :=
  ⟨fun _ => False, Mix.Small.empty (fun _ => id),fun _ h => h.elim⟩

def defaultRecord (T : Action A M V) (D : Beacon.Ports U n) : Defaults D M V :=
  let c : Color p := ⟨0,by omega⟩
  let z := Beacon.Tables.noColor p
  let pack : RightPacket p M V := ⟨z,c,T.zero,none,Dispatch.emptyHistory p,none⟩
  ⟨⟨c,c,blank _ _,T.zero⟩,⟨pack,c,z,blank _ _,T.zero⟩⟩

end
end GSH.Founding
