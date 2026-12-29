module

public import GSH.PortRight.Rename

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortRight
open PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {u₀ u₁ rest : Incidence.Program A M V D b Aux g.d}
    {k₀ k₁ : Nat} {ω : Incidence.Closing D M V} {π : LowPlan p M V}
    {name : VName p}

theorem extended (e : VAddress F u₀ t k q m name)
    (old : WellFormed L t) (new : WellFormed L (u₀++t'))
    (ok : WellFormed L (u₀++t)) (fin : F.Final)
    (kmax : k≤3*g.d)
    (later : Inward F (u₀++t) (u₀++t') q r) (room : 1≤r) :
    Tape.prospect s k t'=Tape.prospect s k t ∧ VAddress F u₀ t' k q m name ∧
    q<F.stop (u₀++t') := by
  obtain ⟨h,past,after,live,live',site,_,amount⟩ := later
  have early := e.early
  have span := F.space.facts
  have := F.space.large
  have high := (F.line (u₀++t)).at_most s.δ (Nat.le_of_lt after)
  have room' := Nat.mul_le_mul_right s.δ room
  rw [Nat.one_mul] at room'
  unfold Tape.prospect at early
  have ext := fin.shared ok new past ⟨live,site⟩
  obtain ⟨prospect,same⟩ := changed (s:=s) (k:=k) past (by omega) (by omega)
  refine ⟨prospect,⟨by rw [prospect];exact e.early,e.fresh,e.counted,
    by rw [prospect];exact (ext.cap (Nat.le_of_lt after)).mp e.cap,?_⟩,by omega⟩
  intro u₁ parallel mark
  rw [prospect] at mark ⊢
  have orig : LowParallel F u₀ u₁ t k :=
    ⟨parallel.final,parallel.last,parallel.left,parallel.right,old,parallel.capL,parallel.capR⟩
  have enough : s.δ+200*s.R≤h-headAt u₀ := by omega
  have eq : (F.line (u₀++t)).site (headAt u₀+(h-headAt u₀))=
      (F.line (u₁++t)).site (headAt u₁+(h-headAt u₀)) := orig.boundary.shield.site enough
  rw [show headAt u₀+(h-headAt u₀)=h by omega] at eq
  have active : Alive (F.line (u₁++t)) (headAt u₁+(h-headAt u₀)) :=
    ⟨by change _ < F.stop _;have := orig.stop;omega,eq.symm.trans site⟩
  have ex := fin.shared orig.new parallel.new (same u₁) active
  have before : headAt u₁+Tape.prospect s k t≤headAt u₁+(h-headAt u₀) := by
    unfold Tape.prospect;omega
  exact echo ex active.2 (e.there orig ((ex.same _ before).trans mark)) before (by omega)


end PortRight
end
end GSH.Mixed.Cold

