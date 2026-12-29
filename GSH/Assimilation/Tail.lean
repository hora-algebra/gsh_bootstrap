module

public import GSH.Assimilation.Letters

@[expose] public section

set_option autoImplicit false
namespace GSH.Assimilation
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}

structure Tail (T : Action A M V) (R : Raw A g) (t u : Tape A M Y g.d) (j j' : Nat) : Prop where
  lengths : headAt t+j'=headAt u+j
  words : ∀ x : Int, 0≤x → fromGap R.letter t j x=fromGap R.letter u j' x
  product : ∀ d n : Nat, 0<d → d≤n →
    prod T (between t (j+d) (j+n))=prod T (between u (j'+d) (j'+n))

theorem plain_tail (h : ∀ x : Int, 0≤x → fromGap R.letter t j x=fromGap R.letter u j' x)
    (lo : d≤n) (hi : j+n≤headAt t) (hi' : j'+n≤headAt u) :
    letters (between t (j+d) (j+n))=letters (between u (j'+d) (j'+n)) := by
  have eq := cut_same (l:=(d:Int)) (r:=(n:Int)) (f:=fromGap R.letter t j)
    (u:=fromGap R.letter u j') (fun _ u _ => h _ (by omega))
  rw [fromGap,fromGap,cut_shift,cut_shift,←Int.natCast_add,←Int.natCast_add,
    ←Int.natCast_add,←Int.natCast_add] at eq
  rw [←cut_between R.letter (by omega) hi,←cut_between R.letter (by omega) hi']
  have e (x y : Int) : x+(y-x)=y := by omega
  simp only [fromGap,cut_shift,Int.add_zero,e]
  exact eq

theorem common_word (h : TwinSuffix T W w w' a b o o' t u)
    (x : Int) (lo : 0≤x) :
    fromGap R.letter t (W.coord w a) x=fromGap R.letter u (W.coord w' b) x := by
  unfold fromGap shift
  by_cases zero : x=0
  · subst x
    have := g.positive
    have := allowances g
    rw [Int.add_zero,Int.add_zero,(h.left.light.1.read h.left.text (x:=a) (by omega) (by omega)).2,
      (h.right.light.1.read h.right.text (x:=b) (by omega) (by omega)).2]
    exact h.slide.letter (by omega) (by omega)
  have eq := congrArg Prod.fst (h.observed (i:=x.toNat) (by omega))
  unfold observed at eq
  rw [signal_label,signal_label,Int.natCast_add,Int.natCast_add,Int.toNat_of_nonneg lo] at eq
  exact eq

theorem positive_part (h : LitSuffix T W w a o t)
    (hi : n+4*g.d≤shelter g) (lo : 0<d) :
    Clear T R t (W.coord w a+d) (W.coord w a+n) := by
  intro k u v
  exact h.light.2 _ (by omega) (by rw [h.fix (Nat.le_refl _)];omega)

theorem shared (h : Together t u j j' k) (first : k<d) (lo : d≤n) :
    between t (j+d) (j+n)=between u (j'+d) (j'+n) := by
  obtain ⟨p,q,l,rfl,rfl,a,b⟩ := h.share
  rw [between_near (by omega) (by omega),between_near (by omega) (by omega),a,b]
  congr 1 <;> omega

theorem twin (laws : Laws T) (h : TwinSuffix T W w w' a b o o' t u) :
    Tail T R t u (W.coord w a) (W.coord w' b) := by
  refine ⟨h.lengths,common_word h,?_⟩
  intro d n lo hi
  obtain ⟨k,margin,eq⟩ := h.together
  by_cases first : k<d
  · rw [shared eq first hi]
  have l := h.left.live
  have r := h.right.live
  have := g.positive
  have early (m : Nat) (u₀ : d≤m) (v₀ : m≤k+1) :
      prod T (between t (W.coord w a+d) (W.coord w a+m))=
      prod T (between u (W.coord w' b+d) (W.coord w' b+m)) := by
    rw [(positive_part h.left (n:=m) (by omega) lo).exact laws (by omega),
        (positive_part h.right (n:=m) (by omega) lo).exact laws (by omega),
        plain_tail (common_word h) u₀ (by omega) (by omega)]
  by_cases late : n≤k+1
  · exact early _ hi late
  rw [between_prod laws t (j:=W.coord w a+(k+1)) (by omega) (by omega),
      between_prod laws u (j:=W.coord w' b+(k+1)) (by omega) (by omega),
      early _ (by omega) (Nat.le_refl _),shared eq (Nat.lt_succ_self k) (by omega)]

end
end GSH.Assimilation
