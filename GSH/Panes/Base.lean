module

public import GSH.Panes.Place

@[expose] public section

/-! The tested initial segment and its quotient. -/
set_option autoImplicit false
namespace GSH.Panes
noncomputable section
open Classical Pack LowPulse Compare
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

structure Frame (D E G T : Type) where
  book : Book D E G T
  seq : Split (@checked D E G T)

theorem build (hd : Listed D) (he : Listed E) (hg : Listed G)
    (ht : Listed T) (tag : T → Letter D E G) : ∃ p : Frame D E G T, p.book.tag=tag := by
  obtain ⟨a⟩ := address ht
  obtain ⟨q⟩ := split _ (slots hd he hg ht)
  exact ⟨⟨⟨tag,a⟩,q⟩,rfl⟩

namespace Frame
variable (p : Frame D E G T) {x y z : Compare.Word D E G T}
    {s : Slot D E G T} {u v w n m : Int}

def base : Base (Slot D E G T) :=
  ⟨p.book.radix,fun s => Int.lt_of_lt_of_le (by decide : (0:Int)<1000000) (p.book.large s)⟩

def cells : Block (Slot D E G T) := ⟨p.base,p.seq.a++p.seq.b,p.seq.nd,p.seq.all⟩

abbrev J := p.cells.size
def P := order p.base p.seq.a
abbrev enc (x : Compare.Word D E G T) := p.cells.enc x
abbrev dec (n : Int) := p.cells.dec n

theorem test_pos : 0<p.P := order_pos _ _
theorem pos : 0<p.J := p.cells.sp

theorem big : 1000000≤p.J :=
  Int.le_trans (p.book.large .home) (suborder p.base (p.seq.all .home))

theorem firstBig : 1000000≤p.P :=
  Int.le_trans (p.book.large .home) (suborder p.base ((p.seq.pre .home).mpr trivial))

theorem div : p.P∣p.J := ⟨_,order_app p.base p.seq.a p.seq.b⟩

theorem pre (h : checked s) (e : n%p.P=m%p.P) : p.dec n s=p.dec m s :=
  in_front p.base ((p.seq.pre s).mpr h) e

theorem pref (h : ∀ s, checked s → x s=y s) : p.enc x%p.P=p.enc y%p.P := by
  have t : value p.base x p.seq.a=value p.base y p.seq.a :=
    value_eq p.base fun i hi => h i ((p.seq.pre i).mp hi)
  change value p.base x (p.seq.a++p.seq.b)%order p.base p.seq.a=
    value p.base y (p.seq.a++p.seq.b)%order p.base p.seq.a
  rw [value_app,value_app,Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,t]

theorem front (h : p.book.ok x) (e : p.enc x%p.P=n%p.P)
    (t : checked s) : p.dec n s=x s := by
  rw [←p.pre t e]
  exact congrFun (p.cells.read h) s

def digit (s : Slot D E G T) : Mix.Gates.Digit :=
  ⟨(exists_place p.base (p.seq.all s)).choose,p.book.radix s,
    (exists_place p.base (p.seq.all s)).choose_spec.1⟩

theorem digit_formula (s : Slot D E G T) (n : Int) :
    p.dec n s=(p.digit s).read n :=
  (exists_place p.base (p.seq.all s)).choose_spec.2 n

theorem dec_mod (e : n%p.J=m%p.J) : p.dec n=p.dec m := by
  change p.cells.dec n=p.cells.dec m
  let z := p.cells.dec (n%p.J)
  have h : p.cells.enc z=n%p.J := p.cells.calculate
    ⟨Int.emod_nonneg _ (Int.ne_of_gt p.pos),Int.emod_lt_of_pos _ p.pos⟩
  exact (p.cells.exact (p.cells.reading (n%p.J)) (by rw [h,Int.emod_emod])).trans
    (p.cells.exact (p.cells.reading (n%p.J)) (by rw [h,Int.emod_emod,e])).symm

theorem reduced (n : Int) : p.enc (p.dec n)=n%p.J := by
  rw [←p.dec_mod (Int.emod_emod n p.J)]
  exact p.cells.calculate ⟨Int.emod_nonneg _ (Int.ne_of_gt p.pos),Int.emod_lt_of_pos _ p.pos⟩

end Frame
end
end GSH.Panes

