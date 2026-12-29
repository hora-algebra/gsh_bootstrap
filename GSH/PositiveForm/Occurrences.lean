import GSH.PositiveForm.Bits
import GSH.PositiveForm.Optimal

/-!
# Counting the stars and complements in the expression tree

For the original grammar with only union, concatenation, complement and
star, two occurrences of each unary operation suffice. Both unary
operations have nesting depth at most one in their respective hierarchies.
-/
set_option autoImplicit false
namespace GSH
variable {A : Type}

def Expr.starCount : Expr A → Nat
  | .empty | .atom _ | .eps => 0
  | .sum x y | .cat x y => x.starCount + y.starCount
  | .compl x => x.starCount
  | .star x => x.starCount + 1

def Expr.complementCount : Expr A → Nat
  | .empty | .atom _ | .eps => 0
  | .sum x y | .cat x y => x.complementCount + y.complementCount
  | .compl x => x.complementCount + 1
  | .star x => x.complementCount

def Expr.complementHeight : Expr A → Nat
  | .empty | .atom _ | .eps => 0
  | .sum x y | .cat x y => max x.complementHeight y.complementHeight
  | .compl x => x.complementHeight + 1
  | .star x => x.complementHeight

namespace PositiveForm

private def Plain (e : Expr A) : Prop :=
  e.height = 0 ∧ e.starCount = 0 ∧ e.complementCount = 0 ∧ e.complementHeight = 0

private theorem one_word (w : Word A) :
    ∃ e : Expr A, Plain e ∧ e.eval = fun u => u = w := by
  induction w with
  | nil => exact ⟨.eps,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  | cons a w ih =>
    obtain ⟨e,⟨h,s,c,d⟩,v⟩ := ih
    refine ⟨.cat (.atom a) e, ?_, GSH.ext fun u => ?_⟩
    · simp [Plain, Expr.height, Expr.starCount, Expr.complementCount,
        Expr.complementHeight,h,s,c,d]
    · simp [Expr.eval,v,join]

private theorem list_words (D : List (Word A)) :
    ∃ e : Expr A, Plain e ∧ e.eval = fun u => u ∈ D := by
  induction D with
  | nil => exact ⟨.empty,⟨rfl,rfl,rfl,rfl⟩,GSH.ext fun w => by simp [Expr.eval]⟩
  | cons w D ih =>
    obtain ⟨e,⟨h,s,c,d⟩,v⟩ := one_word w
    obtain ⟨f,⟨h',s',c',d'⟩,v'⟩ := ih
    refine ⟨.sum e f,?_,GSH.ext fun u => ?_⟩
    · simp [Plain, Expr.height, Expr.starCount, Expr.complementCount,
        Expr.complementHeight,h,s,c,d,h',s',c',d']
    · simp [Expr.eval,v,v',either]

theorem side_counts (D : List (Word A)) (t : Side A) :
    ∃ e : Expr A, e.eval = side D t ∧ e.height = 1 ∧ e.starCount = 1 ∧
       e.complementCount = 0 ∧ e.complementHeight = 0 := by
  obtain ⟨d,⟨h,s,c,v⟩,m⟩ := list_words D
  obtain ⟨p,⟨hp,sp,cp,vp⟩,mp⟩ := list_words t.initial
  obtain ⟨q,⟨hq,sq,cq,vq⟩,mq⟩ := list_words t.final
  obtain ⟨b,⟨hb,sb,cb,vb⟩,mb⟩ := list_words t.direct
  refine ⟨.sum b (.cat p (.cat (.star d) q)),?_⟩
  simp [side, Expr.height, Expr.starCount, Expr.complementCount, Expr.complementHeight,
    Expr.eval,h,s,c,v,m,hp,sp,cp,vp,mp,hq,sq,cq,vq,mq,hb,sb,cb,vb,mb]

end PositiveForm
open PositiveForm

/-- Two stars and two complements suffice, counted as tree occurrences.
This bound is simultaneous with height one for each operation. -/
theorem two_stars (ha : Listed A) (L : Lang A) (reg : Regular L) :
    ∃ e : Expr A, e.eval = L ∧ e.height = 1 ∧ e.starCount = 2 ∧
       e.complementCount = 2 ∧ e.complementHeight = 1 := by
  have reg' : Regular (neg L) := regular_of_bound (generalized_star_height ha L reg).compl
  obtain ⟨D,P,E,B,k⟩ := single_intersection ha (neg L) reg'
  obtain ⟨x,xm,xh,xs,xc,xd⟩ := side_counts D ⟨E false,P,B false⟩
  obtain ⟨y,ym,yh,ys,yc,yd⟩ := side_counts D ⟨E true,P,B true⟩
  refine ⟨.sum (.compl x) (.compl y), GSH.ext fun w => ?_, ?_⟩
  · classical
    simp only [Expr.eval, xm,ym,either,neg]
    have hw := (k w).2
    unfold neg at hw
    exact ⟨fun h => Classical.byContradiction fun nl => h.elim
      (fun n => n (hw.mp nl).1) (fun n => n (hw.mp nl).2),
      fun l => by
        by_cases x' : side D ⟨E false,P,B false⟩ w
        · exact Or.inr fun y' => hw.mpr ⟨x',y'⟩ l
        · exact Or.inl x'⟩
  · simp [Expr.height, Expr.starCount, Expr.complementCount, Expr.complementHeight,
      xh,xs,xc,xd,yh,ys,yc,yd]

theorem regular_iff_intersection (ha : Listed A) (L : Lang A) :
    Regular L ↔ ∃ (D P : List (Word A)) (E B : Bool → List (Word A)), ∀ w,
      L w ↔ side D ⟨E false,P,B false⟩ w ∧ side D ⟨E true,P,B true⟩ w := by
  constructor
  · intro reg
    obtain ⟨D,P,E,B,k⟩ := single_intersection ha L reg
    exact ⟨D,P,E,B,fun w => (k w).2⟩
  · rintro ⟨D,P,E,B,k⟩
    obtain ⟨_,x,e⟩ := sideExpr_spec D ⟨E false,P,B false⟩
    obtain ⟨_,y,f⟩ := sideExpr_spec D ⟨E true,P,B true⟩
    rw [GSH.ext k]
    exact regular_of_bound (AtMost.inter (n:=1) ⟨_,x,e⟩ ⟨_,y,f⟩)

end GSH
