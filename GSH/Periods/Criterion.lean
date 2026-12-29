module

public import GSH.Periods.Threshold

@[expose] public section

/-! The exact test I of §15.1, also on bounded local
readings that start with the genuine source letter. -/
set_option autoImplicit false
namespace GSH.Periods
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
open Survey Mix.Period
variable {X : Type} {f f' : High.Line A} {j' b' q' r' len cap : Nat} {m : Int}
variable {J : Survey.Reading F X} {input : Input A M X s g}
variable {d₀ d₁ : Sample A M X s g}
open High Dispatch
variable {u₀ v₀ : Int} {h h' : High.Line A} {family : High.Family K.n}

def onset (S : Dispatch.Station K P) := (100*S.width).toNat
def cutoff (S : Dispatch.Station K P) := 400*S.width

theorem limits (S : Dispatch.Station K P) :
    0≤(S.F.lev K.n).M ∧ (S.F.lev K.n).M<onset S ∧
      (onset S:Int)<cutoff S ∧ cutoff S<S.F.N := by
  have := S.width_bounds
  have : 0<S.F.a := S.F.ap
  unfold cutoff onset Station.width at *
  omega

theorem bounds (S : Dispatch.Station K P) (h : j<K.n) :
    0≤(S.F.lev (j+1)).W ∧ (S.F.lev (j+1)).W<onset S := by
  have hj : j+1≤K.n := h
  have u := S.F.general hj
  have := u.width
  have := u.ap
  have a := S.F.prior_width hj
  have := S.F.grow hj (Nat.le_refl _)
  have := S.width_bounds
  unfold onset Station.width at *
  omega

def test (S : Dispatch.Station K P) (f h : High.Line A) :=
  ∀ j, Stop S f j → Same (S.F.lev (j+1)).W (cutoff S) f h

theorem criterion (shape : S.Shape f u₀ family) :
    test S f h ↔
      (family.late=true → Same (S.F.lev (family.h.val+1)).W (cutoff S) f h) := by
  constructor
  · exact fun e k => e _ ((shape_stop shape).mpr ⟨k,rfl⟩)
  intro e j b
  obtain ⟨k,rfl⟩ := (shape_stop shape).mp b
  exact e k

theorem transfer (eq : Same 0 (cutoff S) f f') (same : Same 0 (cutoff S) h h') :
    test S f h → test S f' h' := by
  have y := limits S
  have z : Same 0 (S.F.lev K.n).M f f' := fun x l r => eq x l (by omega)
  intro a j k x l r
  have lo : 0≤x := Int.le_trans (bounds S k.1).1 l
  exact ((eq x lo r).symm.trans (a j ((stop_eq z).mpr k) x l r)).trans (same x lo r)

theorem equivalent (eq : Same 0 (cutoff S) f f') (same : Same 0 (cutoff S) h h') :
    test S f h ↔ test S f' h' :=
  ⟨transfer eq same,transfer (fun x l r => (eq x l r).symm) (fun x l r => (same x l r).symm)⟩

end
end GSH.Periods
