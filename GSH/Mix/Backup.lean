module

public import GSH.Mix.Gates
public import GSH.Mix.Addresses

@[expose] public section

/-!
The exceptional-center argument for the positive prohibition (§15.5).
For each digit a different intended angular index may be used. No
single unexceptional index for all digits is assumed.
-/

set_option autoImplicit false
namespace GSH.Mix.Backup

open GSH.Mix.Carry
open GSH.Mix.Gates
open GSH.Mix.Addresses

variable {A I : Type} {n u t k v : Int}

structure Setup (A I : Type) where
  period : Int
  pos : 0<period
  marks : Book A
  color : A → Int
  centered : ∀ x, Center period (color x)
  gate : Gate
  digit : I → Digit
  F : I → Int → Prop
  allowance : I → A → Int → Prop

namespace Setup
variable (s : Setup A I)

/-- The right-side color and digit checks for a specific difference. -/
def check (y : Int) (X f : A) : Prop :=
  Close s.period y (s.color X-s.color f) (s.period/50) ∧
  ∀ i, (s.digit i).test (Gate.difference (s.F i) (s.allowance i f))
    (y/s.gate.D) 15

/-- A true earlier positive with a shifted source must be vetoed at
the required lift. The unshifted case uses just a single address. -/
theorem earlier {x y : Int} (X f : A)
    (relative : Close s.marks.order t (s.marks.addr X-s.marks.addr f) 0)
    (sufficient : k ≤ s.gate.D) (room : 1000*k ≤ s.period)
    (error : -k ≤ v-x-y ∧ v-x-y ≤ k)
    (origin : Close s.period v (s.color X) (s.period/100))
    (intrinsic : ∀ i, (s.digit i).test (s.F i) (s.gate.G v) 6)
    (actual : Close s.period x (s.color f) (s.period/1000))
    (letters : ∀ i, s.allowance i f ((s.digit i).read (s.gate.G x))) :
    s.marks.smallVeto (s.check y) t := by
  by_cases same : X=f
  · left
    rwa [same,Int.sub_self] at relative
  · right
    right
    refine ⟨X,f,⟨fun eq => same (Option.some.inj eq),relative⟩,
       positive_color room error origin actual,?_⟩
    intro i
    exact s.gate.positive_reject _ (intrinsic i) (letters i) (by omega) (by omega)

theorem unshifted (X : A) (y : Int)
    (single : Close s.marks.order t (s.marks.addr X) 0) :
    s.marks.smallVeto (s.check y) t := by
  right
  left
  refine ⟨X,?_,?_⟩
  · simp
  · simpa [Book.atOpt,value] using single

/-- A fixed intended index h and each of its good digits are eligible
for the proof. Other digits may be exceptional for this same h. -/
def free (i : I) (h : A) : Prop :=
  s.allowance i h = fun d => d=0

/-- A small-phase right age in the P band with the simultaneous
upper-digit facts used in §§9.5–9.8. -/
def backup (y : Int) : Prop :=
  s.period ≤ 8*(y%s.period) ∧ 8*(y%s.period) ≤ 5*s.period ∧
    ∀ i, (s.digit i).test (s.F i) (s.gate.R y) 21

/-- If every surviving positive candidate fails this prohibition, the
whole nearby unshifted family has the fallback color and digit tests.
The independent age bound and alignment tests remain geometric premises. -/
theorem all_lost {eligible : A → Prop} {x y : A → Int}
    (sufficient : k ≤ s.gate.D) (room : 1000*k ≤ s.period)
    (nontrivial : ¬Small eligible 2)
    (many : ∀ i, ¬Small (fun h => eligible h ∧ s.free i h) 2)
    (split : ∀ h, eligible h → x h + y h=n)
    (actual : ∀ h, eligible h →
        Close s.period (x h) (s.color h) (s.period/1000))
    (letters : ∀ i h, eligible h → s.free i h →
        (s.digit i).read (s.gate.G (x h))=0)
    (lost : ∀ h, eligible h → ∃ t,
        Close s.marks.order t (u-s.marks.addr h) 0 ∧ s.marks.smallVeto (s.check (y h)) t) :
    ∃ X, Close s.marks.order u (s.marks.addr X) 0 ∧
      Close s.period n (s.color X) (s.period/30) ∧
      ∀ v, -k ≤ v-n → v-n ≤ k → s.backup v := by
  obtain ⟨X,center,proof⟩ := s.marks.backup
    (test := fun h => s.check (y h)) lost nontrivial
  have removed : Small (s.marks.loss u 0) 2 := s.marks.two u s.marks.pos
  have base : ∃ h, eligible h ∧ ¬s.marks.loss u 0 h := by
    by_cases yes : ∃ h, eligible h ∧ ¬s.marks.loss u 0 h
    · exact yes
    · exact False.elim (nontrivial (removed.implies
       (fun h e => Classical.byContradiction fun no => yes ⟨h,e,no⟩)))
  obtain ⟨h,e,safe⟩ := base
  have cp := color_backup (split h e) (actual h e) (proof h e safe).1
  have all : ∀ i, (s.digit i).test (s.F i) (s.gate.R n) 19 := by
    intro i
    have good : ∃ f, eligible f ∧ s.free i f ∧ ¬s.marks.loss u 0 f := by
      by_cases yes : ∃ f, eligible f ∧ s.free i f ∧ ¬s.marks.loss u 0 f
      · exact yes
      · exact False.elim (many i (removed.implies (fun f available =>
          Classical.byContradiction fun no => yes ⟨f,available.1,available.2,no⟩)))
    obtain ⟨f,hf,ff,nf⟩ := good
    have hit := (proof f hf nf).2 i
    rw [show s.allowance i f=(fun d => d=0) from ff] at hit
    exact s.gate.positive_backup _ (split f hf) (letters i f hf ff) hit
  refine ⟨X,center,cp,?_⟩
  intro v lo hi
  obtain ⟨color1,color2⟩ := safe_band (s.centered X) s.pos room cp ⟨lo,hi⟩
  refine ⟨color1,color2,?_⟩
  exact fun i => s.gate.backup_band _ (all i) (by omega) (by omega)

end Setup
end GSH.Mix.Backup

