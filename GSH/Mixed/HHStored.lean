module

public import GSH.Mixed.HHOrder

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


namespace StoredClaim
variable (claim : StoredClaim J E w q x₀ u e₀ i c₀ k o)
include claim


theorem pack (b : Frontier E w q) :
    Queue.trial J E w x₀ q i k u (EchoTable.after F w q) e₀ o := by
  have := claim.before
  have := claim.early
  have r := claim.origin.2.1
  have m := claim.finish
  refine ⟨claim.past,claim.early,claim.before,claim.counting,?_,?_⟩
  · rintro ⟨vis,z,y,p,h,d,f⟩
    have early := Nat.lt_of_le_of_lt h.1.order h.order
    exact claim.clear vis z y p h.1 (by omega) (by omega)
      ((EchoTable.Early.actual b early h.1).mpr h)
  rcases claim.issued with ⟨old,eq,rfl,rfl,o⟩|⟨role,rfl,ok,use⟩
  · right
    have u₀ := claim.origin
    rw [Notice.sender,ite_eq_left old,←eq] at u₀
    exact ⟨⟨old,u₀,Fin.ext (by omega),by rw [eq];exact claim.seen⟩,eq,rfl,o⟩
  have fresh := Dossier.kind_fresh (E.announce w i)
  have lo : i<q := by
    have := claim.span
    rcases claim.time with v|⟨_,x⟩
    · omega
    exact (fresh (role.trans x)).elim
  have u₀ := claim.origin
  have no : e₀.role≠.old := fun v => fresh (role.trans v)
  rw [Notice.sender,ite_eq_right no] at u₀
  refine .inl ⟨⟨lo,role,u₀,ok,?_,claim.finish,claim.seen⟩,use⟩
  intro slot
  have good := claim.passed (role.symm.trans ((Dossier.slot_kind _).mpr slot))
  obtain ⟨a,c,n,rfl,_⟩ := PortRef.Owned.spots (E.owns slot).2
  exact ⟨a,c,rfl,(EchoTable.Early.actual b lo n).mp good⟩

end StoredClaim
end
end GSH.Mixed.Cold
