module

public import GSH.Mixed.Endorsed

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

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}


structure Honored (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) (d : Mandate p M V) : Prop where
  ready : S₁.admitted F t j d
  state : S.start=(S₁.advance F t j d).start
  money : (S₁.advance F t j d).table=
    Transport.tape (S.shift (S₁.advance F t j d)) S.table

namespace OrbitSeat
variable (h : OrbitSeat F S t r age letter price)
include h


theorem honor (z : Endorsed S age price z₀)
    (pos : 0<S₁.span F t' j)
    (funds : Pay.Tape.cut (age.val+1) (S₁.aperture F t' j z₀)=
      Transport.tape (S.shift (S₁.advance F t' j z₀)) S.table) :
    Honored F S S₁ t' j z₀ := by
  let δ := S.shift (S₁.advance F t' j z₀)
  let x := (S.first:Int)%U.total
  have a : EqAt U δ x (S₁.place t' j) := by
    rw [EqAt,place]
    simp only [δ,shift,advance_first,x,Int.emod_emod]
    conv => rhs;rw [Int.sub_emod,Int.emod_emod,←Int.sub_emod]
    congr 1
    omega
  obtain ⟨_,k,u,p₀,m₀,rfl⟩ := represented h.check h.hold z.hist z.request z.permit
  have e : S₁.install F t' j z₀=(some (.v p₀ age.val m₀)).map (Transport.child δ) := by
    rw [install,z.short,funds,Transport.install a,k]

  refine ⟨z.ready pos ?_,?_,?_⟩
  · have read := PreparedV (z₀:=z₀) e
    rw [Pay.Tape.lookup,ite_eq_left ⟨read.1,read.2.1⟩,read.2.2.1];rfl
  · change S.start=z₀.next (S₁.place t' j) (S₁.install F t' j z₀)
    rw [e,Transport.next a]
    exact u.symm
  rw [installed_table,e]
  exact funds

end OrbitSeat

end Dossier
end
end GSH.Mixed.Cold

