module

public import GSH.PortProbe.Slots
public import GSH.Mixed.Forecasts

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

open GSH.Beacon
open Mix.Residues

namespace EchoTable
theorem points (U : Tables p) : Listed U.Index := by
  have b : Listed U.Point := Listed.fin _
  have u := b.prod ((color p).prod b)
  have v := b.prod ((color p).prod ((mask p).prod b))
  have w := b.prod (b.prod ((color p).prod ((color p).prod (mask p))))
  exact (u.sumType v).sumType w

theorem test (a : PortRef A M V D b Aux g.d) (i : Nat) (y : U.Index) :
    (∀ goal, U.name i goal=y → U.past goal a.back) ↔
    (∀ goal, U.name ((i:Int)%U.total) goal=y → U.past goal a.norm.back) := by
  have self (x : Int) : EqAt U 0 x x := EqAt.zero.mpr rfl
  have here (goal : Beacon.Target p) : ItemAt U 0 goal goal := by
    cases goal
    · exact .first (self _) (self _) _
    · exact .last (self _) (self _) _ _
    · exact .pair (self _) (self _) _ _ _
  rw [U.stable (Int.emod_emod (i:Int) U.total)]
  exact forall_congr' fun goal =>
    imp_congr_ctx Iff.rfl fun _ => (here goal).past a.norm_ok.past

theorem prepare (F : Almanac T R s C L (Record D M V b Aux)) (k : Tick p) (y : U.Index) :
    Marked (fun w i => Almanac.permitted L w ∧ before F w i k y) := by
  have b := (((F.recorded.near k.val).two Arc.positive And).two
    (F.raw.left.two (Marked.position U.pos).right (fun v i =>
      ∃ z : PortRef A M V D b Aux g.d, v=some z ∧
       ¬ (∀ goal, U.name i goal=y → U.past goal z.back))) And).before
  apply ((Marked.word F.recorded.regular).two b (fun a b => a ∧ ¬b)).iff
  intro w i _
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,?_⟩
    rintro goal eq _ ⟨z,hz,lt,close,rfl⟩
    exact Classical.byContradiction fun e => h ⟨_,Nat.le_of_lt lt,⟨⟨ok,close⟩,lt⟩,
      _,hz.norm F.length_pos,fun t => e ((test z i y).mpr t goal eq)⟩
  rintro ⟨ok,h⟩
  refine ⟨ok,?_⟩
  rintro ⟨j,_,⟨⟨_,close⟩,lt⟩,z,rz,miss⟩
  obtain ⟨v,hv,rfl,rfl⟩ := PortRef.reads_norm rz
  exact miss ((test _ _ _).mp (fun goal eq =>
    h goal eq _ ⟨_,hv,lt,close,rfl⟩))

theorem record (F : Almanac T R s C L (Record D M V b Aux)) :
    Arc (fun w _ i k x => Almanac.permitted L w ∧ before F w i k x) := by
  apply Arc.families (Listed.fin _)
  intro k
  apply Arc.families (points U)
  intro y
  exact (prepare F k y).right

end EchoTable

end
end GSH.Mixed.Cold

