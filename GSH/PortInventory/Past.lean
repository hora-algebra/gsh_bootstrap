module

public import GSH.PortSignal.Pack
public import GSH.Relocation.Inventory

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


namespace PortSignal

open Beacon PortPack Mix.Residues
variable {x₀ x₁ : Int} {v₀ : D.W.Raw} {j₀ : D.W.Mark} {s₀ : Fin n}

open GSH.Relocation Dossier Bulletin
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {μ : Start p M V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {read : ((J.press E cap phi).agenda.queries L).Reader}
    {get : Y → Header p M V (Pulse D M V)}

theorem westShift (req : (Relocation.rows E l t i h r δ).left U x₀) :
    (listAt E l t i h r).left U (x₀+δ) := by
  constructor
  · intro row mem
    obtain ⟨v,f,e⟩ := Relocation.stored mem δ
    exact mt (same_signed e ((EqAt.move U δ x₀).column _)).mpr (req.1 _ f)
  · rintro _ ⟨z,zp,rfl⟩ x v Z
    have a : WAt U δ (z.saved.back z.kind (z.right-δ))
        (z.saved.back z.kind (z.right-0)) := by
      rw [Int.sub_zero]
      unfold Record.back
      split
      · exact .right (Solicits.fix U δ _) _ _
      exact .single ((Solicits.fix U δ _).sub _)
    exact (ItemAt.past (.last (Solicits.fix U δ x) (EqAt.move U δ x₀) v Z) a).mp
      (req.2 _ ⟨z,zp,rfl⟩ _ _ _)

theorem oldShift (req : ∀ x, (Relocation.rows E l t i h r δ).prior x →
    v₀.sees (x₀-x)) :
    ∀ x, (listAt E l t i h r).prior x → v₀.sees (x₀+δ-x) := by
  rintro _ ⟨j,a,rfl⟩
  rw [show x₀+δ-(j-0)=x₀-(j-δ) by omega]
  exact req _ ⟨j,a,rfl⟩

end PortSignal
end
end GSH.Mixed.Cold

