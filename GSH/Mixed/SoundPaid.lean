module

public import GSH.Mixed.SoundFuture
public import GSH.Mixed.SoundWindow

@[expose] public section

/-! A nonterminal bid, plan and price survive all the way to a
genuine visit. The local symbol numbers need not survive. -/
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}


namespace Hearing
variable (dₓ : Hearing J E w u r role i j k hit o) (h : SmoothSite F r w v q) (end₀ : hit≤q)
include dₓ h end₀

theorem smooth (op : Operative J E) : Hearing J E v u r role i j k hit o := by
  have lo := Nat.le_trans (Nat.le_of_lt dₓ.target.1) end₀
  have hi := Nat.le_trans dₓ.early lo
  refine ⟨h.second,dₓ.past,dₓ.proposal h end₀ op,?_,dₓ.early,dₓ.span,dₓ.timely,
    dₓ.regular,(h.same_visit lo).mp dₓ.seat,dₓ.target.transfer h.now h.here.2 end₀,
    ?_,?_,?_,dₓ.omitted h end₀ op,dₓ.challenged h end₀ op⟩
  · rw [←dₓ.announced h end₀ op]
    exact dₓ.source
  · rw [←h.same_block hi,←h.same_block end₀]
    exact dₓ.waited
  · rw [←h.same_block hi,←h.same_block end₀]
    exact dₓ.mature
  intro slot
  exact (dₓ.qualified h end₀ op (by simp [slot])).mp (dₓ.passed slot)

theorem same_bill (laws : Laws T) : Dossier.bill T w k hit o=Dossier.bill T v k hit o := by
  unfold Dossier.bill
  rw [h.same.prod_eq laws (Nat.le_of_lt dₓ.target.1) end₀]

end Hearing

end
end GSH.Mixed.Cold
