module

public import GSH.Mixed.Samples

@[expose] public section

/-!
A base decorated letter at any fixed offset from a query.
Zero-width operations at a boundary can be on either side.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section
variable {α M V D : Type} {d : Nat}

namespace Probe
variable (T : Action α M V) (a : α) (ha : Listed α) (hm : Listed M)
include ha hm

theorem forward (j : Nat) :
    Bilateral (fun x y : Tape α M D d => Tape.base T a (x++y) ((Tape.letters x).length+j)) := by
  have right : Observable (fun y : Tape α M D d => fun s : Option M =>
      (Tape.scan T s y).1[j]?) := by
    apply Observable.families hm.opt
    intro i
    exact (Observable.element (ha.prod hm.opt) j).via (Passes.scan T hm i)
  have t := (Bilateral.left (Observable.lastGap (D:=D) (d:=d) T hm)).two
    (Bilateral.right right) (fun s r => (r s).getD (a,some T.unit))
  have b (x y : Tape α M D d) :
      Tape.base T a (x++y) ((Tape.letters x).length+j) =
        ((Tape.scan T (Tape.lastGap T x) y).1[j]?).getD (a,some T.unit) := by
    unfold Tape.base
    rw [Tape.decorated_append,List.getElem?_append_right (by rw [Tape.decorated_length];omega),
      Tape.decorated_length,Nat.add_sub_cancel_left]
  simp only [b]
  exact t

theorem base : Probe (Tape.base (D:=D) (d:=d) T a) := by
  intro j
  cases j with
  | ofNat n =>
    have index (x : Tape α M D d) : (Tape.width x + Int.ofNat n).toNat =
        (Tape.letters x).length + n := by
      change ((↑(Tape.letters x).length : Int) + (n : Int)).toNat = _
      rw [←Int.natCast_add,Int.toNat_natCast]
    simpa only [index] using (forward T a ha hm (D:=D) (d:=d) n)

  | negSucc n =>
    have past : Observable (fun x : Tape α M D d =>
        ((Tape.decorated T x)[(Tape.letters x).length-(n+1)]?).getD (a,some T.unit)) := by
      simpa only [Tape.decorated_length] using
        (((Observable.back (ha.prod hm.opt) n).via
          (Passes.decorated (d:=d) (D:=D) T hm)).map (fun v => v.getD (a,some T.unit)))
    have yes : Observable (fun x : Tape α M D d => 1≤(Tape.letters x).length) :=
      (Observable.minimum 1).via Passes.letters
    have t := (Bilateral.left yes).branch (Bilateral.left past) (forward T a ha hm 0)
    have eq (x y : Tape α M D d) :
        Tape.base T a (x++y) (Tape.width x+Int.negSucc n).toNat=
          @ite _ (1≤(Tape.letters x).length) (Classical.propDecidable _)
            (((Tape.decorated T x)[(Tape.letters x).length-(n+1)]?).getD (a,some T.unit))
            (Tape.base T a (x++y) ((Tape.letters x).length+0)) := by
      split
      · unfold Tape.base Tape.width
        rw [Tape.decorated_append,List.getElem?_append_left (by rw [Tape.decorated_length];omega)]
        congr 2
        omega
      · congr 1; unfold Tape.width; omega
    simp only [eq]
    exact t

end Probe
end
end GSH.Mixed.Cold
