module

public import GSH.Mixed.Geom.Enclose

@[expose] public section

/-! A phased prefix and its first observed failure. The answer
is unique and unchanged by any sufficiently overlapping probe. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


open Tape
variable {a b q a' b' q' : Nat} {f f' : Line α} {B Q : Panel K w T t}
  {y : Run α → Prior → D}

theorem CleanRun.low (h : CleanRun T R t a b q f) (align : s.g=g.d+1) :
    GSH.Sites.Low s (observed T R t) a b := by
  have := h.least.1
  have := h.small
  refine ⟨q,by omega,by omega,?_⟩
  intro i lo hi
  rw [h.read _ (by omega) hi,h.read _ lo (by omega),Int.natCast_add,h.least.2.1]

theorem Panel.interior (B : Panel K w T t) :
    CleanRun T R t (B.start+1) B.stop B.run.q B.phase :=
  ⟨B.least,B.ok.run.small,fun _ => B.pure⟩

theorem CleanRun.overlap (h : CleanRun T R t a b q f) (k : CleanRun T R t a' b' q' f')
    (span : max a a'+q+q' ≤ min b b') : q=q' ∧ f=f' := by
  have e : f=f' := by
    apply fine_wilf (l:=(max a a':Nat)) (r:=(min b b':Nat))
      h.least.1 k.least.1 h.least.2.1 k.least.2.1 (by omega)
    intro x lo hi
    have u : f x.toNat=f' x.toNat :=
      (h.label (by omega) (by omega)).symm.trans (k.label (by omega) (by omega))
    rwa [Int.toNat_of_nonneg (show 0≤x by omega)] at u
  exact ⟨Int.ofNat_inj.mp (Least.unique (a:=h.least) (b:=k.least) e),e⟩

structure FirstBreak (T : Action α M V) (R : Raw α g)
    (t : Tape α M D g.d) (a b q : Nat) (f : Line α)
    : Prop extends CleanRun T R t a b q f where
  fails : observed T R t b≠(f b,none)

namespace FirstBreak

theorem exists_later {b : Nat} (h : CleanRun T R t a b q f) (start : a≤b) (live : b≤headAt t) :
    ∃ r, b≤r ∧ r≤headAt t ∧ FirstBreak T R t a r q f := by
  by_cases more : observed T R t b=(f b,none)
  · have next : b<headAt t := ((signal_clear _ _ _ _).mp (congrArg Prod.snd more)).1
    have k : CleanRun T R t a (b+1) q f := by
      refine ⟨h.least,h.small,?_⟩
      intro i lo hi
      by_cases equal : i=b
      · rwa [equal]
      exact h.read i lo (by omega)
    obtain ⟨r,l,r',e⟩ := exists_later k (by omega) next
    exact ⟨r,by omega,r',e⟩
  exact ⟨b,Nat.le_refl _,live,h,more⟩
termination_by headAt t-b

variable (h : FirstBreak T R t a b q f)
include h

theorem move (lo : a≤i) (_hi : i≤b) : FirstBreak T R t i b q f :=
  ⟨h.sub lo (Nat.le_refl _),h.fails⟩

theorem agree (k : FirstBreak T R t a' b' q' f')
    (span : max a a'+q+q'≤min b b') : q=q' ∧ f=f' ∧ b=b' := by
  obtain ⟨rfl,rfl⟩ := h.overlap k.toCleanRun span
  refine ⟨rfl,rfl,?_⟩
  rcases Nat.lt_trichotomy b b' with l|e|r
  · exact (h.fails (k.read b (by omega) l)).elim
  · exact e
  · exact (k.fails (h.read b' (by omega) r)).elim

theorem probes (k : FirstBreak T R t a' b' q' f')
    (span : max a a'+2*g.d≤min b b') : q=q' ∧ f=f' ∧ b=b' := by
  have := h.small
  have := k.small
  exact h.agree k (by omega)

end FirstBreak
end
end GSH.Mixed.Geom
