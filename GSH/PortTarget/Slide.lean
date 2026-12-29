module

public import GSH.PortTarget.Offer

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


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

open GSH.Fixture

theorem compressed (h : W.picture y₀ brief r₀) :
    W.picture (W.height brief r₀) brief r₀ := by
  refine ⟨h.size.1,h.2.1.trans ?_,?_⟩
  · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h.residue)
  cases brief with
  | some a =>
    have eq : y₀=a ∧ y₀≤W.Z := h.2.2
    simp [Lens.height,←eq.1,eq.2]
  | none =>
    have lt : W.Y<y₀ := h.2.2
    change W.Y<W.height none r₀
    have := h.size.2.2
    omega

theorem shown (wide : Almanac.Sufficient W F)
    (ex : Almanac.ExposedU W a cut y₀ q₀ r₀ brief)
    (old : Cove.West a z)
    (margin : (z.input:Int)<z.saved.atU z.right) :
    ∃ c₁ : Nat, (c₁:Int)=z.saved.atU z.right ∧
    Almanac.ExposedU W z c₁ (W.height brief r₀) q₀ r₀ brief ∧
      W.T∣(c₁:Int)-cut-((z.output:Int)-a.output) ∧
      q₀∣(c₁:Int)-cut-((z.output:Int)-a.output) ∧
      (cut:Int)+(z.output:Int)≤(c₁:Int)+a.output := by
  let c₁ := (z.saved.atU z.right).toNat
  have here : (c₁:Int)=z.saved.atU z.right := Int.toNat_of_nonneg (by omega)
  have save := old.y.symm.trans ex.stored
  have e : (c₁:Int)=z.right-W.height brief r₀*q₀ := by
    rw [here,Record.atU,save,ex.known.letters ex.positive ex.short wide.wide]
  refine ⟨c₁,here,⟨⟨old.left ▸ ex.angle.1,old.right ▸ ex.angle.2⟩,
    ex.positive,ex.short,compressed ex.known,save,e,by omega⟩,?_⟩
  have q := ex.actual
  have tr := old.trim
  unfold PortRef.right at e q
  have key : (c₁:Int)-cut-((z.output:Int)-a.output)=
      (y₀-W.height brief r₀)*q₀ := by rw [Int.sub_mul];omega
  have lo : 0≤y₀-W.height brief r₀ := by have := ex.known.size.2.2;omega
  have := Int.mul_nonneg lo (Int.le_of_lt ex.positive)
  rw [key]
  exact ⟨Int.dvd_trans ex.known.residue (Int.dvd_mul_right ..),Int.dvd_mul_left ..,by omega⟩

end PortFront
end
end GSH.Mixed.Cold

