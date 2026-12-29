module

public import GSH.Service.Entry
public import GSH.Incidence.Compare

@[expose] public section

/-! Chapter 18. The default at a high with a missing anchor is
its own letter coordinate, including on a translated history. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
variable (F : Almanac T R s C L Y) (S : Station K P)
namespace Almanac
variable (B : Board K H Y g.d)
    {t t' : Tape A M Y g.d} {i j a : Nat}
open Beacon Incidence

def anchor (t : Tape A M Y g.d) (i : Nat) :=
  if F.okHigh S B t i then F.firstAt S B t i else i

def steady (t : Tape A M Y g.d) (i : Nat) :=
  (F.highData S B t i).getD ⟨Dispatch.initial p T,none,fun _ => T.zero⟩

def highRow (t : Tape A M Y g.d) (i : Nat) :=
  Past.atEnd (F.steady S B t i).command.1.data.forecast (F.anchor S B t i)

def highColumn (t : Tape A M Y g.d) (i : Nat) :=
  Future.place (.high (F.steady S B t i).command.1.x) i

theorem steady_marked : Marked (F.steady S B) :=
  (F.high_marked S B).map (fun v => v.getD ⟨Dispatch.initial p T,none,fun _ => T.zero⟩)

theorem anchor_mod {m : Int} (pos : 0<m) :
    Marked (fun t i => (F.anchor S B t i:Int)%m) := by
  let v : Tape A M Y g.d → Nat → Int := fun _ i => (i:Int)%m
  have x : Marked v := Marked.position pos
  have yes := (F.read_marked S B x).two x (fun a b => a.getD b)
  have eq : (fun t i => (F.anchor S B t i:Int)%m) =
      (fun t i => (F.readFirst S B v t i).getD (v t i)) := by
    funext t i
    unfold anchor readFirst
    split <;> rfl
  rw [eq]
  exact yes

variable (U : Tables p)

def highRowAt (t : Tape A M Y g.d) (i : Nat) :=
  Past.atEnd (F.steady S B t i).command.1.data.forecast ((F.anchor S B t i:Int)%U.total)

def highColumnAt (t : Tape A M Y g.d) (i : Nat) :=
  Future.place (.high (F.steady S B t i).command.1.x) ((i:Int)%U.total)

theorem marked_row : Marked (F.highRowAt S B U) :=
  (F.steady_marked S B).two (F.anchor_mod S B U.pos)
    (fun v a => Past.atEnd v.command.1.data.forecast a)

theorem marked_column : Marked (F.highColumnAt S B U) :=
  (F.steady_marked S B).two (Marked.position U.pos)
    (fun v i => Future.place (.high v.command.1.x) i)

theorem row_same : RowsAt U 0 (F.highRow S B t i) (F.highRowAt S B U t i) :=
  EqAt.row (EqAt.zero.mpr (Int.emod_emod _ _).symm) _

theorem column_same :
    ColumnsAt U 0 (F.highColumn S B t i) (F.highColumnAt S B U t i) :=
  EqAt.column (EqAt.zero.mpr (Int.emod_emod _ _).symm) _

end Almanac
end
end GSH.Mixed.Cold
