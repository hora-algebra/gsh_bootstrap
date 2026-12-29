module

public import GSH.PortSignal.Visits
public import GSH.PortInk.Lookup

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

abbrev Weak (D : Beacon.Ports U n) := Fin D.plain.toNat → D.W.Raw → Prop
abbrev Pulse (D : Beacon.Ports U n) (M V : Type) :=
  Start p M V → Weak D

def key (D : Ports U n) (d : Int) : Fin D.plain.toNat :=
  ⟨(d%D.plain).toNat,by
    have := D.plainPos
    have := Int.emod_lt_of_pos d D.plainPos
    omega⟩

theorem readKey (d : Int) :
    ((key D d).val:Int)=d%D.plain :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt D.plainPos))

theorem listed (D : Ports U n) (hm : Listed M) (hv : Listed V) :
    Listed (Pulse D M V) :=
  Cold.arrows (Start.listed _ hm hv) (Cold.arrows (Listed.fin _)
    (Cold.arrows (View.listed _ _) props))

def signal (E : Ledger F) (l : Nat)
    (w : Journal A M (Record D M V b Aux) g.d)
    (r i : Nat) : Pulse D M V :=
  fun u d v => Open E l w r i u.past v (i-(-d.val:Int))

theorem measured (E : Ledger F) (l : Nat) (hv : Listed V) : Arc (signal E l) := by
  apply Arc.families (Start.listed _ F.hm hv)
  intro u
  apply Arc.families (Listed.fin _)
  intro d
  apply Arc.families (View.listed D.W.X.order p.B)
  intro ω
  let ζ := (-d.val:Int)
  have fact := (((kept (D:=D) u.past ω ζ).two
    (slots F (PortPack.budget p l E.radius) ω ζ).right And).two
    (watch F l ω ζ).right And).two (active E ω ζ) And
  apply (fact.two F.marked_arrival.right (fun g t => g ∧ t ∧ ω.sees (-ζ))).iff
  intro w r k _ _
  have same : (k:Int)-ζ-k= -ζ := by omega
  constructor
  · rintro ⟨⟨⟨⟨one,ok,two⟩,_,three⟩,_,four⟩,⟨_,arrived⟩,see⟩
    exact ⟨ok,arrived,one,two,by rw [same];exact see,three,four⟩
  intro e
  change Open E l w r k u.past ω (k-ζ) at e
  exact ⟨⟨⟨⟨e.kept,e.ok,e.low⟩,e.ok,e.live⟩,e.ok,e.settled⟩,⟨e.ok,e.regular⟩,
    by rw [←same];exact e.here⟩

end PortSignal

end
end GSH.Mixed.Cold

