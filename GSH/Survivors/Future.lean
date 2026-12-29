module

public import GSH.Tether.Cross
public import GSH.Mixed.Geom.BatchText

@[expose] public section

/-!
After the central low group every support starts strictly
after the receiving coordinate on both tapes. This is true
even if the two initial supports have different starts.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Avoider

variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}
    {l r l' r' : List (Run A)}
    {t t' : Geom.Tape A M D g.d}
    {y y' : Run A → Geom.Prior → D}
    {U : Panel K u T t} {V₁ : Panel K v T t'}


namespace AlignedTail

theorem following_iff (split : K.runs u=l++F::r) (good : F.Yes R u (2*K.pre))
    (lo : F.lo≤a) (past : a+4*g.d≤F.stop R) :
    H∈r ↔ H.Yes R u (2*K.pre) ∧ a<H.lo := by
  rw [Control.later_iff split]
  apply and_congr_right
  intro yes
  constructor
  · intro after
    have high := good.ordered yes (by have := K.wide;omega) after
    have := good.inner (by have := K.wide;have :=g.positive;omega)
    omega
  exact fun later => Nat.lt_of_le_of_lt lo later

variable (h : AlignedTail K u v a b F G)
include h

theorem matching (left : K.runs u=l++F::r) (right : K.runs v=l'++G::r') :
    Batch K u v a b r r' := by
  have first := K.runs_sorted u
  have second := K.runs_sorted v
  rw [left] at first
  rw [right] at second
  exact Batch.guide (i:=0) h.slide
    (List.pairwise_cons.mp (List.pairwise_append.mp first).2.1).2
    (List.pairwise_cons.mp (List.pairwise_append.mp second).2.1).2
    (fun _ => following_iff left h.west h.lo h.past)
    (fun _ => following_iff right h.east h.next h.later)

theorem previous (eq : F.output K u p+b=G.output K v q+a) :
    Previous a b (F.after K u p) (G.after K v q) :=
  ⟨eq,_,_,rfl,rfl,h.stop⟩

end AlignedTail
end
end GSH.Fixture

