module

public import GSH.GuardBook.Earlier

@[expose] public section

/-!
The two unilateral tests that consume an address and a phase
have independent costs on an intended sweep. Both counts are
uniform in the entire displacement window.
-/
set_option autoImplicit false
namespace GSH.GuardBook
noncomputable section
open Classical
variable {A P R I : Type} {x y z w u v h : Int}
variable {s : Scale} {i : I} {a : A} {p : P} {o : R}
open Pack
variable {m n : Key A P R I} {d l r : Vec (Place A P R I)}
variable {t : R} {g f : Vec (Place A P R I)}
variable {i' j : Name I} {u₀ v₀ L : Vec (Place A P R I)}
    {X : Key A P R I}

variable {k k' : Fin 20}

theorem Scale.separated (s : Scale) (n : k.val<k'.val) :
    s.level k + s.gap ≤ s.level k' := by
  have h := Int.mul_le_mul_of_nonneg_right
    (show ((k.val:Int)+1)+1≤k'.val+1 by omega) (Int.le_of_lt s.gp)
  rwa [Int.add_mul _ 1,Int.one_mul] at h

theorem Scale.localizes (s : Scale) (x : Int)
    (u : Near s.b (x-s.level k) 0 s.r₂)
    (v : Near s.b (x-s.level k') 0 s.r₂) : k=k' := by
  have i := s.levelbound k
  have j := s.levelbound k'
  have a := u.shift (s.level k)
  have b := v.shift (s.level k')
  rw [Int.sub_add_cancel,Int.zero_add] at a b
  have h := a.symm.trans b
  have strict : 2*s.r₂<s.gap := by unfold gap;have := s.rp;omega
  have margin : 20*s.gap<s.b-(s.r₂+s.r₂) := by
    unfold gap Scale.b step
    have := s.rp
    omega
  have t := Addresses.interior s.bp (a:=s.level k) (b:=s.level k')
    (r:=s.r₂+s.r₂) (by omega) (by omega) (s.level_ok _).1 (s.level_ok _).2 h
  apply Fin.ext
  by_cases lt : k.val<k'.val
  · have := s.separated lt
    omega
  by_cases gt : k'.val<k.val
  · have := s.separated gt
    omega
  omega

def phaseLost (s : Scale) (a : A) (p : P) (g : Vec (Place A P R I))
    (k : Fin 20) := Near s.b (g (.check a p)-s.level k) 0 s.r₂

def nameLost (s : Scale) (a : A) (g : Vec (Place A P R I)) (j : Name I) :=
  Addresses.Failure s.step s.r₂ (panel g a) j

theorem phase_necessary (send : m.Left s l) (u : m.atPhase a p)
    (b : m.knob=some k) (eq : valSum l r=g)
    (fail : Near s.b (valSum r v₀ (.check a p)) 0 s.r₂) :
    phaseLost s a p (valSum g v₀) k := by
  rw [phaseLost,←eq]
  change Near _ (l _+r _+v₀ _-_) _ _
  rw [Key.left_paid send u b,Int.add_assoc,show s.level k + (r (.check a p) + v₀ (.check a p)) - s.level k=r (.check a p) + v₀ (.check a p) by omega]
  exact fail

theorem name_necessary (send : m.Left s l) (u : m.native a)
    (b : m.index=some j) (eq : valSum l r=g)
    (fail : Addresses.reject s.step s.r₂ (panel (valSum r v₀) a) j) :
    nameLost s a (valSum g v₀) j := by
  refine Addresses.translate ?_ fail
  intro f
  rw [←eq,←Key.left_owner send u b]
  unfold panel valSum
  omega

theorem phase_cost (s : Scale) (a : A) (p : P) {V : Vec (Place A P R I) → Prop}
    (g : Vec (Place A P R I)) (few : Mix.Small V 2) :
    Mix.Small (fun k => ∃ v, V v ∧ phaseLost s a p (valSum g v) k) 2 := by
  have one (w : Vec (Place A P R I)) : Mix.Small (phaseLost s a p (valSum g w)) 1 :=
    Mix.Small.unique (fun _ _ i j => s.localizes _ i j)
  exact few.bind (r:=fun w => phaseLost s a p (valSum g w)) (n:=1)
    (fun z _ => one z)

theorem name_cost (s : Scale) (a : A) {V : Vec (Place A P R I) → Prop}
    (g : Vec (Place A P R I)) (few : Mix.Small V 2) :
    Mix.Small (fun j => ∃ v, V v ∧ nameLost s a (valSum g v) j) 82 :=
  Addresses.family (Int.le_of_lt s.rp) s.room few (fun v => panel (valSum g v) a)

end
end GSH.GuardBook

