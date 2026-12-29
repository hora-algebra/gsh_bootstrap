module

public import GSH.Avoider.Find

@[expose] public section

/-!
A common observation on two charts. Coordinates of the second chart
are shifted by t. The very last common site z is visible, but its
signal is not. Product observations may begin earlier than site
observations. Near a receiving seam this difference is essential.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section

variable {α M V : Type} {d : Scale} {C F : Chart d M V}
  {T : Action α M V} {t l z b p q x y i j k θ : Nat} {e : Bool}

def Pair (t z x y : Nat) := x+t=y ∨ z<x ∧ z+t<y

namespace Pair
theorem le (h : Pair t z x y) (before : x≤z) : x+t=y := by unfold Pair at h; omega
theorem right (h : Pair t z x y) (before : y≤z+t) : x+t=y := by unfold Pair at h; omega
theorem upto (h : Pair t z x y) (lim : q≤z) : x≤q ↔ y≤q+t := by unfold Pair at h; omega
theorem under (h : Pair t z x y) (lim : q≤z) : x<q ↔ y<q+t := by unfold Pair at h; omega
end Pair

structure Link (C F : Chart d M V) (t b l z : Nat) : Prop where
  small : C.Valid
  full : F.Valid
  observed : b≤l
  tip : C.site z
  sites : ∀ x, l≤x → x≤z → (C.site x ↔ F.site (x+t))
  clocks : ∀ x, l≤x → x<z → C.site x → C.theta x+t=F.theta (x+t)
  signals : ∀ x, l≤x → x<z → C.site x → C.signal x=F.signal (x+t)
  products : ∀ x y, b≤x → x≤y → y≤z → C.product x y=F.product (x+t) (y+t)

namespace Link
variable (h : Link C F t b l z)
include h

theorem lit (lo : l≤x) (hi : x<z) : C.lit x ↔ F.lit (x+t) := by
  by_cases short : z≤x+3*d.R
  · have pt := h.sites z (by omega) (Nat.le_refl _)
    exact iff_of_true ⟨z,by omega,short,h.tip⟩
      ⟨z+t,by omega,by omega,pt.mp h.tip⟩
  constructor
  · rintro ⟨k,s,r,yes⟩
    exact ⟨k+t,by omega,by omega,(h.sites _ (by omega) (by omega)).mp yes⟩
  rintro ⟨k,s,r,yes⟩
  refine ⟨k-t,by omega,by omega,(h.sites _ (by omega) (by omega)).mpr ?_⟩
  rwa [show k-t+t=k by omega]

theorem dist (lo : l≤θ+d.lead) (hi : j≤z) :
    C.dist θ j=F.dist (θ+t) (j+t) := by
  have eq := count.translate (a:=θ+d.lead) (b:=j) (P:=C.lit) (Q:=F.lit) (t:=t)
    (fun i k a => h.lit (by omega) (by omega))
  unfold Chart.dist
  rw [eq,show θ+d.lead+t=θ+t+d.lead by omega]
  omega

theorem pass (lo : l≤θ+d.lead) (hi : j≤z) :
    C.pass θ e j ↔ F.pass (θ+t) e (j+t) := by
  constructor
  · rintro ⟨pt,hit⟩
    have := C.high (θ:=θ) (t:=j) (by have := threshold_size d e; omega)
    exact ⟨(h.sites _ (by omega) hi).mp pt,by rwa [←h.dist lo hi]⟩
  rintro ⟨pt,hit⟩
  have := F.high (θ:=θ+t) (t:=j+t) (by have := threshold_size d e; omega)
  exact ⟨(h.sites _ (by omega) hi).mpr pt,by rwa [h.dist lo hi]⟩

theorem floorA (lo : l≤θ+d.lead) (e : Bool) : l≤C.cross θ e := by
  have := C.above (h.small.crossing θ e)
  have size : d.lead<d.G := by unfold Scale.lead Scale.G; have := d.scale; omega
  omega

theorem floorB (lo : l≤θ+d.lead) (e : Bool) : l+t≤F.cross (θ+t) e := by
  have := F.above (h.full.crossing (θ+t) e)
  have size : d.lead<d.G := by unfold Scale.lead Scale.G; have := d.scale; omega
  omega

theorem crossPair (lo : l≤θ+d.lead) (e : Bool) :
    Pair t z (C.cross θ e) (F.cross (θ+t) e) := by
  have upper : C.cross θ e≤z → F.cross (θ+t) e≤C.cross θ e+t := by
    intro lim
    exact first_le ((h.pass lo lim).mp (h.small.crossing _ _))
  have lower : F.cross (θ+t) e≤z+t → C.cross θ e+t≤F.cross (θ+t) e := by
    intro lim
    have := h.floorB lo e
    have hit : C.pass θ e (F.cross (θ+t) e-t) := by
      apply (h.pass lo (by omega)).mpr
      rw [show F.cross (θ+t) e-t+t=F.cross (θ+t) e by omega]
      exact h.full.crossing _ _
    have before : C.cross θ e≤F.cross (θ+t) e-t := first_le hit
    omega
  unfold Pair
  omega

theorem eligibility (start : l≤p) (before : p<z) (site : C.site p) (hi : j≤z) :
    C.eligible p j ↔ F.eligible (p+t) (j+t) := by
  have lo : l≤C.theta p+d.lead := by have := h.small.tick _ site; omega
  have eq := h.dist lo hi
  rw [h.clocks _ start before site] at eq
  constructor
  · rintro ⟨pt,lower,upper⟩
    have := C.high lower
    exact ⟨(h.sites _ (by omega) hi).mp pt,by omega,by omega⟩
  rintro ⟨pt,lower,upper⟩
  have := F.high lower
  have := h.clocks _ start before site
  exact ⟨(h.sites _ (by omega) hi).mpr pt,by omega,by omega⟩

theorem rank (start : l≤p) (before : p<z) (site : C.site p) (hi : j≤z) :
    count (C.eligible p) 0 j=count (F.eligible (p+t)) 0 (j+t) := by
  have eq := count.translate (a:=0) (b:=j) (P:=C.eligible p) (Q:=F.eligible (p+t)) (t:=t)
    (fun i _ stop => h.eligibility start before site (by omega))
  have none : count (F.eligible (p+t)) 0 t=0 := by
    apply count.none
    intro i _ early test
    have := (h.full.target ((h.sites p start (by omega)).mp site) test).2.1
    omega
  rw [eq,count.split (F.eligible (p+t)) (Nat.zero_le t) (by omega),none]
  simp

theorem located {k : Rank} (left : C.site p) (right : F.site q)
    (floor : l≤p) (pair : Pair t z p q) (hi : j≤z) :
    C.located p k j ↔ F.located q k (j+t) := by
  by_cases early : p<z
  · have := pair.le (Nat.le_of_lt early)
    subst q
    unfold Chart.located
    rw [h.eligibility floor early left hi,h.rank floor early left hi]
  have size : 2≤d.G := by have := d.source; unfold Scale.G; omega
  constructor
  · intro old
    have := (h.small.target left old.1).2.1
    omega
  intro old
  have := (h.full.target right old.1).2.1
  unfold Pair at pair
  omega
end Link
end
end GSH.Avoider.Chart
