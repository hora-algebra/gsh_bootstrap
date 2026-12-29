module

public import GSH.Ages.Readings

@[expose] public section

/-!
At a single exposed low arm no opposite report auxiliary can
be trusted. Only the intrinsic count and the actual announced
primary on the incident side enter the two projections.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mix Mix.Residues
variable {I : Type} {B Y X W : Int}
variable {K : Type} {i : K} {r₀ : Marks K s.Z} {d : Bool} {f g : Face}
    {p : Bottom I B Y X}

namespace Bottom
variable (p : Bottom I B Y X)

def opposite (s : Scale) (n y : Int) := s.detects p.T n y ∧ y≤Y

theorem short_unique (l : -1≤x) (h : x≤X) (a : -1≤y) (b : y≤X)
    (e : x%p.codeMod=y%p.codeMod) : x=y := by
  have := p.room
  have u := Mix.Residues.congr_add (u:=1) e rfl
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at u
  omega

theorem counterRight (w : p.size∣s.W) (z : Int)
    (right : g.age s%p.codeMod=0) :
    f.age s%p.codeMod=f.sum s g z%p.codeMod ∧
    f.age s%p.T=(f.sum s g z-(g.age s%p.T))%p.T := by
  have t := Int.dvd_trans (Int.dvd_trans p.tdiv w) s.controls
  have m := Int.dvd_trans (Int.dvd_trans p.cdiv w) s.controls
  have b := Int.add_mul_emod_self_right (f.age s+g.age s) z s.period
  unfold Face.sum
  constructor
  · rw [down b m,Int.add_emod,right,Int.add_zero,Int.emod_emod]
  · rw [Int.sub_emod,down b t,Int.emod_emod,←Int.sub_emod,Int.add_sub_cancel]

theorem counterLeft (w : p.size∣s.W) (z : Int)
    (left : f.age s%p.T=0) :
    g.age s%p.T=f.sum s g z%p.T := by
  have t := Int.dvd_trans (Int.dvd_trans p.tdiv w) s.controls
  have b := Int.add_mul_emod_self_right (f.age s+g.age s) z s.period
  rw [Face.sum,down b t,Int.add_emod,left,Int.zero_add,Int.emod_emod]

theorem zeroRight (w : p.size∣s.W) (h : f.U s r₀ i d)
    (short : g.shortRight s) (left : f.age s%p.T=0) (z : Int) :
    p.opposite s (f.sum s g z) y ↔ g.age s=y ∧ y≤Y := by
  have t := Int.dvd_trans (Int.dvd_trans p.tdiv w) s.controls
  have x := h.detect short p.T z t left
  constructor
  · rintro ⟨a,b⟩
    exact ⟨s.unique x a,b⟩
  · rintro ⟨rfl,b⟩;exact ⟨x,b⟩

theorem longRight (w : p.size∣s.W) (z : Int)
    (left : f.age s%p.T=0) (active : Y<g.age s%p.T) :
    ¬p.opposite s (f.sum s g z) y := by
  rw [p.counterLeft (g:=g) w z left] at active
  exact fun h => s.short_false h.2 h.1 p.tp active

theorem signedLeft (w : p.size∣s.W) (z : Int)
    (right : g.age s%p.codeMod=0) (h : -1≤f.age s) (k : f.age s≤X) :
    (∀ x, -1≤x → x≤X → (f.sum s g z)%p.codeMod=x%p.codeMod → f.age s=x) ∧
    (∀ i, ¬p.long i (f.sum s g z)) := by
  have e := (p.counterRight (f:=f) w z right).1
  refine ⟨fun x u v d => p.short_unique h k u v (e.trans d),?_⟩
  intro i
  unfold long
  rw [←e]
  exact p.separated h k

theorem longLeft (w : p.size∣s.W) (z : Int)
    (right : g.age s%p.codeMod=0) {j : I} (h : p.long j (f.age s)) :
    (∀ x, -1≤x → x≤X → (f.sum s g z)%p.codeMod≠x%p.codeMod) ∧
    (∀ i, p.long i (f.sum s g z) ↔ i=j) := by
  have e := (p.counterRight (f:=f) w z right).1
  have actual : p.long j (f.sum s g z) := e.symm.trans h
  refine ⟨?_,fun i => ⟨fun q => p.unique q actual,fun a => a.symm ▸ actual⟩⟩
  intro x u v d
  exact p.separated (i:=j) u v (d.symm.trans actual)

end Bottom
end GSH.Counter

