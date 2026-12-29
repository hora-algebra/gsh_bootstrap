module

public import GSH.PortSignal.Slots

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

theorem old_at (h : Replacement p) (ω : D.W.Raw) (x₀ x₁ : Int) (r : Nat)
    (e : EqAt U r x₀ x₁) :
    (∀ i f, retained h i f → i≤capacity p →
      ¬U.channel.table.signed f.row.reveal
        (U.channel.table.offer 0 (Future.place .singleV x₀))) ↔
    (∀ v, Archive.deposited h r v → (trial (D:=D) ω x₁).L v) := by
  have eq := show U.channel.table.offer 0 (Future.place .singleV x₀)=
    U.channel.table.offer r (Future.place .singleV x₁) from e.column _
  rw [eq]
  constructor
  · rintro a _ ⟨i,f,u,y,rfl⟩
    exact mt (Archive.signifies r f _).mp (a _ _ u y)
  intro a i f u y
  exact mt (Archive.signifies r f _).mpr (a _ ⟨_,_,u,y,rfl⟩)

theorem kept (h : Replacement p) (ω : D.W.Raw) (ζ : Int) :
    Arc (fun (_ : Journal A M (Record D M V b Aux) g.d) r k =>
      ∀ v, Archive.deposited h r v → (trial (D:=D) ω (k-ζ)).L v) := by
  apply ((Marked.position U.pos).left.two (Marked.position U.pos).right
    (fun r k => ∀ i f, retained h i f → i≤capacity p →
     ¬U.channel.table.signed f.row.reveal
       (U.channel.table.offer 0 (Future.place .singleV (k-ζ-r))))).iff
  intro w r k _ _
  exact old_at (D:=D) h ω _ _ r (congr_sub (congr_sub (Int.emod_emod _ _) rfl)
    (Int.emod_emod _ _))

def high (E : Ledger F) (ω : D.W.Raw) (ζ : Int)
    (w : Journal A M (Record D M V b Aux) g.d) (r i : Nat) :=
  ∀ j, r≤j → F.Prior (capacity p) w i j →
    block (F.changed w) j+E.times.near<block (F.changed w) i →
    (trial (D:=D) ω (i-ζ)).L (E.voice.row (erase w) j)

theorem active (E : Ledger F) (ω : D.W.Raw) (ζ : Int) :
    Arc (fun w r k => Almanac.permitted L w ∧ high E ω ζ w r k) := by
  have a := (F.arc_prior (capacity p)).two (F.recorded.near E.times.near)
    (fun g h => g ∧ ¬h)
  have v := E.voice.readRow.erase.left.two (Marked.position U.pos).right
    (fun row k => ¬ (trial (D:=D) ω (k-ζ)).L row)
  have b₀ := (Arc.positive.map (fun _ => True)).between (a.two v And)
  apply ((Arc.literal F.recorded.regular).two b₀ (fun g h => g ∧ ¬h)).iff
  intro w r k _ _
  have eq (j : Nat) := old (v₀:=ω)
    (show RowsAt U 0 (E.voice.row (erase w) j) _ from rfl) (source U k (ζ))
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun j low prior far => ?_⟩
    exact Classical.byContradiction fun u =>
      h ⟨j,low,Nat.le_of_lt prior.1,trivial,⟨⟨ok,prior⟩,fun e => (Nat.not_le.mpr far) e.2⟩,
        mt (eq _).mpr u⟩
  rintro ⟨ok,h⟩
  refine ⟨ok,?_⟩
  rintro ⟨j,low,_,_,⟨⟨_,prior⟩,far⟩,miss⟩
  exact miss ((eq _).mp (h j low prior (Nat.lt_of_not_ge (fun e => far ⟨ok,e⟩))))



end PortSignal

end
end GSH.Mixed.Cold

