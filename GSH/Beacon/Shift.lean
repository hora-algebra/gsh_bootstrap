module

public import GSH.Beacon.Book

@[expose] public section

/-!
Deterministic simultaneous shift tables for §19.2. In the first
table each request has one coordinate. In the second, each positive
argument has one coordinate where it contains a mark. Its mark is
chosen to keep every reversed argument clear in that coordinate.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
variable {A : Type} {B c : Nat} {P : Int}

theorem pad (a : A) {q : A → Prop} (small : Small q B) :
    ∃ f : Fin B → A, ∀ x, q x → ∃ i, f i=x := by
  obtain ⟨l,b,all⟩ := small
  refine ⟨fun i => (l[i.val]?).getD a,?_⟩
  intro x hx
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp (all x hx)
  refine ⟨⟨j,by omega⟩,?_⟩
  simp [List.getElem?_eq_getElem hj,h]

theorem finSmall (b : Nat) : Small (fun _ : Fin b => True) b :=
  ⟨List.finRange b,by simp,fun x _ => Count.fin_mem x⟩

theorem finFree {q : Fin c → Prop} (small : Small q B) (room : B<c) :
    ∃ x, ¬q x := by
  obtain ⟨x,_,free⟩ := small.avoid (Count.fin_nd c) (by simpa)
  exact ⟨x,free⟩

structure Need (X : Type) where
  base : Int
  plus : Bool
  val : X

def Need.atCut (w : Need A) (t : Int) :=
  if w.plus then w.base+t else w.base-t

structure Shift (B c : Nat) where
  order : Int
  pos : 0<order
  E : Int → Fin c → Prop
  width : ∀ t, Small (E t) B
  cover : ∀ q : Need (Fin c) → Prop, Small q B →
    ∃ t, ∀ w, q w → E (w.atCut t%order) w.val

namespace Shift
variable (b : Bank (Fin B) (fun m : Large (c:Int) => m.val) P)

def colors (t : Int) (x : Fin c) := ∃ i, t%(b.pick i).val=x.val

theorem cap (t : Int) : Small (colors b t) B := by
  have one (i : Fin B) (_ : True) :
      Small (fun x : Fin c => t%(b.pick i).val=(x.val:Int)) 1 :=
    Small.unique fun _ _ e d => Fin.ext (by omega)
  unfold colors
  simpa only [true_and, Nat.mul_one] using
    (finSmall B).bind (r:=fun i (x : Fin c) =>
      t%(b.pick i).val=(x.val:Int)) one

theorem realize (w : Fin B → Need (Fin c)) :
    ∃ t, ∀ i, colors b ((w i).atCut t%b.size) (w i).val := by
  let z := fun i => if (w i).plus then ((w i).val.val:Int)-(w i).base
                                 else (w i).base-(w i).val.val
  obtain ⟨t,all⟩ := b.solve z
  refine ⟨t,fun i => ⟨i,?_⟩⟩
  rw [Int.emod_emod_of_dvd _ (b.divisor i)]
  have eq := all i
  have hi : ((w i).val.val:Int)<(b.pick i).val :=
    Int.lt_trans (by omega : ((w i).val.val:Int)<c) (b.pick i).property
  have ok := Int.emod_eq_of_lt (by omega) hi
  unfold Need.atCut
  unfold z at eq
  split
  · rename_i h
    rw [ite_eq_left h] at eq
    rw [congr_add (x:=(w i).base) rfl eq,show (w i).base+
        (((w i).val.val:Int)-(w i).base)=(w i).val.val by omega,ok]
  · rename_i h
    rw [ite_eq_right h] at eq
    rw [congr_sub (x:=(w i).base) rfl eq,show (w i).base-
        ((w i).base-((w i).val.val:Int))=(w i).val.val by omega,ok]

theorem generate (B : Nat) (cc : 0<c) : Generate (@order B c) := by
  intro p hp
  obtain ⟨b⟩ := bank (Listed.fin B) (large c) hp
  refine ⟨⟨b.size,b.pos,colors b,cap b,?_⟩,b.pos,b.cop⟩
  intro q sm
  obtain ⟨w,all⟩ := pad ⟨0,false,⟨0,cc⟩⟩ sm
  obtain ⟨t,e⟩ := realize b w
  refine ⟨t,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := all x hx
  exact e i

end Shift

structure Binary (B : Nat) where
  order : Int
  pos : 0<order
  test : Int → Bool
  cover : ∀ q : Int → Prop, Small q B → ∃ t, ∀ a, q a →
    test ((a-t)%order)=true ∧ test ((t-a)%order)=false

namespace Binary

abbrev Label (B : Nat) := Fin (2*B+1)
abbrev Dial (B : Nat) := Spread (Label B) 0

theorem choose (b : Dial B) (a : Fin B → Int) (i : Fin B) :
    ∃ x, ∀ j, ¬b.loss (a i-a j) 0 x := by
  have few := (finSmall B).bind (r:=fun j => b.loss (a i-a j) 0)
    (fun j _ => b.two _ b.pos)
  obtain ⟨x,ok⟩ := finFree few (by omega)
  exact ⟨x,fun j fail => ok ⟨j,trivial,fail⟩⟩

variable (b : Bank (Fin B) (fun d : Dial B => d.order) P)

def marked (t : Int) : Prop :=
  ∃ i : Fin B, ∃ x, Carry.Close (b.pick i).order t ((b.pick i).addr x) 0

theorem solve (a : Fin B → Int) : ∃ t, ∀ j,
    marked b ((a j-t)%b.size) ∧ ¬marked b ((t-a j)%b.size) := by
  have ok (i : Fin B) := choose (b.pick i) a i
  let x := fun i => (ok i).choose
  obtain ⟨t,e⟩ := b.solve (fun i => a i-(b.pick i).addr (x i))
  have hit (i : Fin B) : Carry.Close (b.pick i).order (a i-t) ((b.pick i).addr (x i)) 0 := by
    apply Carry.Close.of_eq_mod
    have eq := congr_sub (x:=a i) rfl (e i)
    rw [show a i-(a i-(b.pick i).addr (x i))=(b.pick i).addr (x i) by omega] at eq
    exact eq
  refine ⟨t,fun j => ⟨⟨j,x j,?_⟩,?_⟩⟩
  · apply Carry.Close.of_eq_mod
    rw [Int.emod_emod_of_dvd _ (b.divisor j)]
    exact (hit j).congr
  · rintro ⟨i,y,rev⟩
    have r := rev.congr
    rw [Int.emod_emod_of_dvd _ (b.divisor i)] at r
    have h := (hit i).add (Carry.Close.of_eq_mod r)
    rw [show a i-t+(t-a j)=a i-a j by omega] at h
    apply (ok i).choose_spec j
    exact ⟨some y,none,by simp,by simpa only [Book.atOpt,value,Int.sub_zero,Int.zero_add,x] using h⟩

theorem generate (B : Nat) : Generate (@order B) := by
  intro p hp
  obtain ⟨b⟩ := bank (Listed.fin B)
    (makeSpread (Listed.fin (2*B+1)) (Int.le_refl 0)) hp
  refine ⟨⟨b.size,b.pos,fun t => decide (marked b t),?_⟩,b.pos,b.cop⟩
  intro q sm
  obtain ⟨a,all⟩ := pad 0 sm
  obtain ⟨t,e⟩ := solve b a
  refine ⟨t,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := all x hx
  exact ⟨decide_eq_true (e i).1,decide_eq_false (e i).2⟩

end Binary

end
end GSH.Beacon
