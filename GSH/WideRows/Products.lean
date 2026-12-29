module

public import GSH.WideRows.Agreement

@[expose] public section

/-!
The products are carried along translated representatives. Only the
source restart and the target coordinate change may cross an unknown
interval. Store those two entries verbatim.
-/
set_option autoImplicit false
namespace GSH.WideRows
open GSH.RowBounds GSH.High GSH.Avoider GSH.Scan
open GSH.Mix.Keys

variable {n k i : Nat} {τ a b t : Int} {A M V : Type}
    {f u : Line A} {j s : Family n} {F : Frame n τ k} {Z : Markers A F}
    (T : Action A M V)

namespace Witness
variable (w v : Witness Z j f t s)

def label (i : Nat) := edge (block T w.g) w.p i

theorem translated_edge (ok : Models F j f u)
    (lo : start s≤i) (hi : i+1<n) (reg : ¬change j (i+1)) :
    w.label T (i+1) =
      (block T (template f u j (i+1)) (w.state i).rep (w.state (i+1)).rep,
       (w.state i).back ^^ (w.state (i+1)).back) := by
  have a := WideRows.room w.src lo (show i<n by omega)
  have b := w.run.bounds i (by omega)
  have c := positive F (show i<n by omega)
  have src := basic (w.run.step i (by omega)) (by omega)
  dsimp only [reading] at src
  have hi' := w.run.bounds (i+1+1) hi
  have x := w.src.1
  have space := fits F j hi
  have same := same_words w.align w.tgt ok hi
  have zone : MatchAt w.g (template f u j (i+1)) w.x (backshift j (i+1) w.l)
      (duration F j (i+1)) := same
  have prod := displace zone (i:=(w.p (i+1)).rep-w.x) (j:=(w.p (i+1+1)).rep-w.x)
    (by omega) (by omega)
  simp only [label,edge,state,block,move,reading,δ,steady reg]
  congr 2
  rw [show w.x+((w.p (i+1)).rep-w.x)=(w.p (i+1)).rep by omega,
      show w.x+((w.p (i+1+1)).rep-w.x)=(w.p (i+1+1)).rep by omega] at prod
  rw [prod]
  congr 1 <;> omega

def code : Int × (Bool × Bool) × Bool × (M × Bool) × (M × Bool) :=
  (w.error,Ordinary.Sectors.sector F t s j w.x w.l w.error,(w.state (start s)).back,
   w.label T (start s),w.label T j.h.val)

theorem inject (hp : Pure F j f) (ok : Models F j f u)
    (eq : w.code T=v.code T) :
    piece T s w.g w.p=piece T s v.g v.p := by
  simp only [code,Prod.mk.injEq] at eq
  obtain ⟨err,sec,bit,firstEntry,jEntry⟩ := eq
  have same {k : Nat} (x : start s≤k) (y : k<n) :=
    w.det v hp ok (fun _ a b => w.cap_eq v err sec a b) bit x y
  funext idx
  suffices E : ∀ i, s.h.val<i → i<n → w.label T i=v.label T i from
    E _ idx.property idx.val.isLt
  intro i lo hi
  by_cases fst : i=start s
  · rw [fst]; exact firstEntry
  by_cases atJ : i=j.h.val
  · rw [atJ]; exact jEntry
  cases i with
  | zero => omega
  | succ i =>
    have := first s
    have l : start s≤i := by omega
    have reg : ¬change j (i+1) := fun b => atJ b.1
    rw [w.translated_edge T ok l hi reg,v.translated_edge T ok l hi reg]
    rw [same l (by omega),same (k:=i+1) (by omega) hi]

end Witness
end GSH.WideRows
