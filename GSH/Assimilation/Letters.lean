module

public import GSH.Mixed.Geom.QuietInterval
public import GSH.Mixed.Geom.SameFuture
public import GSH.Mixed.Geom.StripBounds

@[expose] public section

/-! Separate the short unstamped scan from the ordered
product after it. Positive distance from the seam matters. -/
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

theorem bare_prod (laws : Laws T) (lo : i≤j)
    (free : ∀ k, i≤k → k<j → ¬Touches t k) :
    prod T (between t i j)=T.prod (letters (between t i j)) := by
  induction t generalizing i j with
  | nil => exact T.nil.symm
  | cons σ t ih =>
    by_cases jp : j=0
    · rw [show i=j by omega,between_equal]
      exact T.nil.symm
    have h : 0<j := by omega
    by_cases pos : i=0
    · subst i
      exact prod_between_clear laws (Nat.zero_le _) (fun _ k => free _ (Nat.zero_le _) k)
    rw [between_cons_next (by omega) h]
    apply ih (by omega)
    intro k first last u
    exact free _ (by omega) (by omega) (u.right [σ])

def Clear (T : Action A M V) (R : Raw A g) (t : Tape A M Y g.d) (i j : Nat) :=
  ∀ k, i≤k → k<j → (observed T R t k).2=none

namespace Clear
variable (h : Clear T R t i j)
include h

theorem inside (lo : i<j) : j≤headAt t := by
  have := ((signal_clear _ _ _ _).mp (h (j-1) (by omega) (by omega))).1
  omega

theorem exact (laws : Laws T) (lo : i≤j) :
    prod T (between t i j)=T.prod (letters (between t i j)) :=
  bare_prod laws lo (fun _ a b => ((signal_clear _ _ _ _).mp (h _ a b)).2.1)

theorem literal (laws : Laws T) (lo : i<j) :
    prod T (between t i j)=block T (fromGap R.letter t i) 0 (j-i) := by
  rw [h.exact laws (by omega),block,cut_between R.letter (by omega) (h.inside lo)]

end Clear

theorem fromGap_move (a : A) (t : Tape A M Y g.d) (i j : Nat) :
    shift (fromGap a t i) (j-i:Int)=fromGap a t j := by
  funext x
  unfold fromGap shift
  congr 1
  omega

theorem after_join (a : A) (last : j≤k) (ok : k≤headAt t) :
    block T (fromGap a t i) (j-i) (k-i)=T.prod (letters (between t j k)) := by
  rw [←cut_between a last ok,←fromGap_move a t i j,block,cut_shift]
  congr 2 <;> omega

end
end GSH.Assimilation
