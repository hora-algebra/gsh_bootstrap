module

public import GSH.PortProbe.Standing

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


namespace PortProbe
open GSH.Beacon
variable {ω : Incidence.Opening D V}
open Mix.Residues

def area (F : Almanac T R s C L (Record D M V b Aux)) (m : Nat)
    (ω : Incidence.Opening D V) (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :=
  ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    z.output<i → block (F.changed w) i≤block (F.changed w) z.output+m →
    (trial ω (i-100*(s.δ:Int))).L z.row ∧ (trial ω (i-100*(s.δ:Int))).W z.back

theorem source (U : Tables p) (i : Nat) (x : Int) :
    EqAt U 0 (i-x) ((i:Int)%U.total-x) := by
  rw [EqAt.zero]
  exact congr_sub (Int.emod_emod _ _).symm rfl

theorem slots (F : Almanac T R s C L (Record D M V b Aux)) (m : Nat)
    (ω : Incidence.Opening D V) :
    Marked (fun w i => Almanac.permitted L w ∧ area F m ω w i) := by
  have test := (((F.recorded.near m).two Arc.positive And).two
    (F.raw.left.two (Marked.position U.pos).right (fun v i =>
      ∃ z : PortRef A M V D b Aux g.d, v=some z ∧
       ¬ ((trial ω (i-100*(s.δ:Int))).L z.row ∧ (trial ω (i-100*(s.δ:Int))).W z.back))) And).before
  apply ((Marked.word F.recorded.regular).two test (fun a b => a ∧ ¬b)).iff
  intro w i _
  have eq (z : PortRef A M V D b Aux g.d) :=
    and_congr (old (ω:=ω) z.norm_ok.row (source U i (100*s.δ)))
      (weak (ω:=ω) z.norm_ok.past (source U i (100*s.δ)))
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun z hz lt close => ?_⟩
    exact Classical.byContradiction fun e => h ⟨_,Nat.le_of_lt lt,⟨⟨ok,close⟩,lt⟩,
      _,hz.norm F.length_pos,mt (eq z).mpr e⟩
  rintro ⟨ok,h⟩
  refine ⟨ok,?_⟩
  rintro ⟨j,_,⟨⟨_,close⟩,lt⟩,z,rz,miss⟩
  obtain ⟨v,hv,rfl,rfl⟩ := PortRef.reads_norm rz
  exact miss ((eq _).mp (h _ hv lt close))

theorem watch (F : Almanac T R s C L (Record D M V b Aux)) (l : Nat)
    (ω : Incidence.Opening D V) :
    Marked (fun w i => Almanac.permitted L w ∧
      ∀ j, F.Prior l w i j → ω.pilot.sees (i-100*(s.δ:Int)-j)) := by
  have test := ((F.arc_prior l).two ((Marked.position D.W.X.big).left.two
    (Marked.position D.W.X.big).right (fun j i => ω.pilot.sees (i-100*s.δ-j)))
    (fun h a => h ∧ ¬a)).before
  apply ((Marked.word F.recorded.regular).two test (fun a b => a ∧ ¬b)).iff
  intro w i _
  have eq (j : Nat) :
      ω.pilot.sees ((i:Int)%D.W.X.order-100*s.δ-((j:Int)%D.W.X.order)) ↔
      ω.pilot.sees (i-100*(s.δ:Int)-j) := by
    unfold Beacon.View.sees
    rw [congr_sub (congr_sub (Int.emod_emod (i:Int) D.W.X.order) rfl)
      (Int.emod_emod (j:Int) D.W.X.order)]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun j t => Classical.byContradiction fun e => ?_⟩
    exact h ⟨_,Nat.le_of_lt t.1,⟨ok,t⟩,mt (eq _).mp e⟩
  rintro ⟨ok,v⟩
  exact ⟨ok,fun ⟨_,_,⟨_,p⟩,e⟩ => e ((eq _).mpr (v _ p))⟩


end PortProbe
end
end GSH.Mixed.Cold

