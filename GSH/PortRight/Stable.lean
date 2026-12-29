module

public import GSH.PortRight.Forward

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

open GSH.Beacon

theorem kept (fin : F.Final) (forward : Forward E)
    (ok : WellFormed L t) (wf : WellFormed L v)
    (past : SamePast t v q) (alive : Alive (F.line t) q)
    (before : i<q)
    (gap : (F.line t).clock s.δ i+(scope m+100)*s.δ<(F.line t).clock s.δ q) :
    Same E t v i m := by
  have exp := fin.shared ok wf past alive
  have early : (F.line v).clock s.δ i+(scope m+100)*s.δ<(F.line v).clock s.δ q := by
    rw [←exp.clock alive.2 (Nat.le_of_lt before),←exp.clock alive.2 (Nat.le_refl _)]
    exact gap
  rw [Nat.add_mul] at early
  constructor
  · rintro z ⟨known,close⟩
    have lt : z.output<q := by
      apply Nat.lt_of_not_ge
      intro le
      have l := (F.line v).ordered s.δ le
      have a := (F.line v).at_most s.δ (Nat.sub_le z.output (100*s.δ))
      unfold bill distance at close
      omega
    refine ⟨known.from_past past.symm lt,?_⟩
    rw [bill,exp.clock alive.2 (Nat.le_of_lt before),
      exp.clock alive.2 (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt lt))]
    exact close
  rintro h ⟨live,close⟩
  have le : (F.line v).next h<q := by
    have estimate : (F.line v).clock s.δ ((F.line v).next h)≤
        (F.line v).clock s.δ h+100*s.δ := (F.actual v wf).metric.cost_high live.1
    apply Nat.lt_of_not_ge
    intro large
    have a := (F.line v).ordered s.δ large
    unfold distance at close
    omega
  have where₀ : h≤q := by
    apply Nat.le_of_not_gt
    intro lt
    have a := (F.line v).ordered s.δ (Nat.le_of_lt lt)
    unfold distance at close
    omega
  have here : Alive (F.line t) h :=
    ⟨Nat.lt_of_le_of_lt where₀ alive.1,(exp.same h where₀).trans live.2⟩
  refine ⟨⟨here,?_⟩,?_⟩
  · rw [exp.clock alive.2 (Nat.le_of_lt before),exp.clock alive.2 where₀]
    exact close
  apply forward ok wf (past.smooth _) alive here
  rw [(exp.next (i:=h) (.inl rfl)).resolve_right (fun hg => Nat.not_lt_of_ge (Nat.le_of_lt le) hg.2)]
  exact Nat.le_of_lt le


end PortRight
end
end GSH.Mixed.Cold

