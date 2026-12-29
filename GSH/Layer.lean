module

public import GSH.Cyclic

@[expose] public section

/-!
Signed ordinary digit sumsets and the unilateral tests of §2.3.
Here we use all comparison digits. The optional compression by a small
family of maps is not needed for the existential one-stage result.
-/

set_option autoImplicit false
namespace GSH

def Digit (B t : Int) := 0 ≤ t ∧ t < B
def Signed (B t : Int) := -B < t ∧ t < B

structure Sides (B : Int) where
  L : Int → Prop
  R : Int → Prop
  lb : ∀ {u}, L u → Signed B u
  rb : ∀ {v}, R v → Signed B v
  good : ∀ {u v}, L u → R v → Digit B (u+v)
  full : ∀ {t}, Digit B t → ∃ u v, L u ∧ R v ∧ u+v=t

namespace Sides
variable {B s : Int}

def swap (P : Sides B) : Sides B where
  L := P.R
  R := P.L
  lb := P.rb
  rb := P.lb
  good := fun u v => by rw [Int.add_comm]; exact P.good v u
  full := fun h => by
    obtain ⟨u,v,hu,hv,e⟩ := P.full h
    exact ⟨v,u,hv,hu,(Int.add_comm ..).trans e⟩

def left (h : Digit B s) : Sides B where
  L u := u=s
  R v := Digit B (s+v)
  lb := by unfold Digit at h; intro u e; unfold Signed; omega
  rb := by unfold Digit at h; intro v g; unfold Digit at g; unfold Signed; omega
  good := by rintro _ _ rfl g; exact g
  full := by
    intro t ht
    exact ⟨s,t-s,rfl,by rw [show s+(t-s)=t by omega]; exact ht,by omega⟩

def right (h : Digit B s) : Sides B := (left h).swap

def special {d : Int} (hd : 0 < d) : Sides (28*d) where
  L x := (-5*d ≤ x ∧ x < 3*d) ∨ (7*d ≤ x ∧ x < 11*d)
  R y := y = 5*d ∨ y = 13*d ∨ y = 17*d
  lb := by intro u h; unfold Signed; omega
  rb := by intro v h; unfold Signed; omega
  good := by intro u v h g; unfold Digit; omega
  full := by
    intro t h
    unfold Digit at h
    by_cases a : t < 8*d
    · exact ⟨t-5*d,5*d, by omega, by omega, by omega⟩
    by_cases b : t < 16*d
    · exact ⟨t-13*d,13*d, by omega, by omega, by omega⟩
    by_cases c : 20*d ≤ t ∧ t < 24*d
    · exact ⟨t-13*d,13*d, by omega, by omega, by omega⟩
    exact ⟨t-17*d,17*d, by omega, by omega, by omega⟩

theorem special_far {d δ x y : Int} (hd : 0 < d) (h : δ < d)
    (hx : (special hd).L x) (hy : (special hd).R y) :
    ¬Close (28*d) (δ+δ) x y := by
  simp only [special] at hx hy
  intro bad
  by_cases c : y ≤ x
  · exact bad.excluded (by omega) (by omega)
  · exact bad.symm.excluded (by omega) (by omega)

end Sides

namespace Layers

inductive Role where
  | inner | extL | extR
  deriving DecidableEq

variable {T : Type} {d δ : Int}
abbrev Check (T : Type) := T × T × T × T

def extOK (r : Role) (P : Sides (28*d)) : Prop :=
  (r = .extL → ∀ x, P.L x → x=0) ∧ (r = .extR → ∀ y, P.R y → y=0)

def innerPair (r : T → Role) (u v : T) : Prop :=
  u ≠ v ∧ r u = .inner ∧ r v = .inner

def otherPair (r : T → Role) (w z : T) : Prop :=
  (r w = .inner ∨ r w = .extL) ∧ (r z = .inner ∨ r z = .extR) ∧
  (r w ≠ .inner ∨ r z ≠ .inner)

def separates (D : T → Sides (28*d)) (δ : Int) (u v w z : T) : Prop :=
  ∀ a b c e, (D u).L a → (D v).R b → (D w).L c → (D z).R e →
    ¬ Close (28*d) (δ+δ) (a+b) (c+e)

def off (hd : 0 < d) : Role → Sides (28*d)
  | .inner | .extL => Sides.left (s:=0) (by unfold Digit; omega)
  | .extR => Sides.right (s:=0) (by unfold Digit; omega)

theorem off_ext (hd : 0 < d) (r : Role) : extOK r (off hd r) := by
  cases r <;> simp [off,extOK,Sides.right,Sides.swap,Sides.left]

theorem off_l (hd : 0 < d) {r : Role} (hr : r=.inner ∨ r=.extL)
    {x : Int} (h : (off hd r).L x) : x=0 := by
  rcases hr with rfl|rfl <;> exact h

theorem off_r (hd : 0 < d) {r : Role} (hr : r=.extR)
    {x : Int} (h : (off hd r).R x) : x=0 := by subst r; exact h

theorem compare (hd : 0 < d) (hδ : δ < d) (r : T → Role) {u v w z : T}
    (p : innerPair r u v) (q : otherPair r w z) :
    ∃ D : T → Sides (28*d), (∀ t, extOK (r t) (D t)) ∧ separates D δ u v w z := by
  classical
  obtain ⟨uv,ru,rv⟩ := p
  obtain ⟨rw,rz,o⟩ := q
  have wz : w ≠ z := by grind
  let R := Sides.right (B:=28*d) (s:=0) (by unfold Digit; omega)
  let U := Sides.left (B:=28*d) (s:=4*d) (by unfold Digit; omega)
  let V := Sides.right (B:=28*d) (s:=4*d) (by unfold Digit; omega)
  have hR {t : T} (a : r t = .inner ∨ r t = .extR) : extOK (r t) R := by
    rcases a with a|a <;> simp [a,R,Sides.right,Sides.swap,Sides.left,extOK]
  by_cases vw : v = w
  · subst w
    have rz' : r z = .extR := by grind
    let D := fun t => if t = v then Sides.special hd else off hd (r t)
    refine ⟨D,?_,?_⟩
    · intro t
      by_cases k : t=v
      · simp [k,rv,extOK]
      · simpa [D,k] using off_ext hd (r t)
    intro a b c e ha hb hc he
    simp only [D,Ne.symm wz,uv,↓reduceIte] at ha hb hc he
    rw [off_l hd (.inl ru) ha,off_r hd rz' he,Int.zero_add,Int.add_zero]
    exact fun h => Sides.special_far hd hδ hc hb h.symm
  by_cases uz : u = z
  · subst z
    have rw' : r w = .extL := by grind
    let D := fun t => if t = u then Sides.special hd else if t=v then R else off hd (r t)
    refine ⟨D,?_,?_⟩
    · intro t
      by_cases k : t=u
      · simp [k,ru,extOK]
      by_cases j : t=v
      · simpa [D,k,j,Ne.symm uv] using hR (t:=v) (.inl rv)
      · simpa [D,k,j] using off_ext hd (r t)
    intro a b c e ha hb hc he
    simp only [D,Ne.symm uv,Ne.symm vw,wz,↓reduceIte] at ha hb hc he
    have hb' : b=0 := hb
    rw [hb',off_l hd (.inr rw') hc,Int.add_zero,Int.zero_add]
    exact Sides.special_far hd hδ ha he
  have bad : ¬Close (28*d) (δ+δ) (4*d) 0 := fun h => h.excluded (by omega) (by omega)
  by_cases uw : u=w
  · subst w
    have vz : v ≠ z := by grind
    let D := fun t => if t=v then V else if t=z then R else off hd (r t)
    refine ⟨D,?_,?_⟩
    · intro t
      by_cases k : t=v
      · simp [k,rv,extOK]
      by_cases j : t=z
      · simpa [D,k,j,Ne.symm vz] using hR rz
      · simpa [D,k,j] using off_ext hd (r t)
    intro a b c e ha hb hc he
    simp only [D,uv,uz,Ne.symm vz,↓reduceIte] at ha hb hc he
    have hb' : b=4*d := hb
    have he' : e=0 := he
    rw [off_l hd (.inl ru) ha,hb',off_l hd (.inl ru) hc,he',Int.zero_add,Int.zero_add]
    exact bad
  · let D := fun t => if t=u then U else if t=v ∨ t=z then R else off hd (r t)
    refine ⟨D,?_,?_⟩
    · intro t
      by_cases k : t=u
      · simp [k,ru,extOK]
      by_cases j : t=v ∨ t=z
      · have h : r t = .inner ∨ r t = .extR := by grind
        simpa [D,k,j] using hR h
      · simpa [D,k,j] using off_ext hd (r t)
    intro a b c e ha hb hc he
    simp only [D,Ne.symm uv,Ne.symm uw,Ne.symm uz,Ne.symm vw,wz,or_true,true_or,
      false_or,↓reduceIte] at ha hb hc he
    have ha' : a=4*d := ha
    have hb' : b=0 := hb
    have he' : e=0 := he
    rw [ha',hb',off_l hd rw hc,he',Int.add_zero,Int.add_zero]
    exact bad

/-- An individual comparison, with dummy coordinates for unused indices. -/
theorem compare_all (hd : 0 < d) (hδ : δ < d) (r : T → Role) (q : Check T) :
    ∃ D : T → Sides (28*d), (∀ t, extOK (r t) (D t)) ∧
      (innerPair r q.1 q.2.1 → otherPair r q.2.2.1 q.2.2.2 →
        separates D δ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  by_cases h : innerPair r q.1 q.2.1 ∧ otherPair r q.2.2.1 q.2.2.2
  · obtain ⟨D,a,b⟩ := compare hd hδ r h.1 h.2
    exact ⟨D,a,fun _ _ => b⟩
  · exact ⟨fun t => off hd (r t),fun _ => off_ext ..,fun i o => False.elim (h ⟨i,o⟩)⟩

structure Layer (T : Type) (δ d : Int) (r : T → Role) where
  dig : Check T → T → Sides (28*d)
  external : ∀ q t, extOK (r t) (dig q t)
  H : (Check T → Int) → Prop
  hit : ∀ {u v : T} {z : Check T → Int}, innerPair r u v →
    (∀ q, ∃ x y, (dig q u).L x ∧ (dig q v).R y ∧ Close (28*d) δ (x+y) (z q)) → H z
  miss : ∀ {w v : T} {z : Check T → Int}, otherPair r w v →
    (∀ q, ∃ x y, (dig q w).L x ∧ (dig q v).R y ∧ Close (28*d) δ (x+y) (z q)) → ¬ H z

noncomputable def build (hd : 0 < d) (hδ : δ < d) (r : T → Role) :
    Layer T δ d r := by
  let D := fun q => (compare_all hd hδ r q).choose
  let H := fun z : Check T → Int => ∃ u v, innerPair r u v ∧
    ∀ q, ∃ x y, (D q u).L x ∧ (D q v).R y ∧ Close (28*d) δ (x+y) (z q)
  refine ⟨D, fun q => (compare_all hd hδ r q).choose_spec.1,H,?_,?_⟩
  · exact fun {u v _} h p => ⟨u,v,h,p⟩
  · rintro w t z h p ⟨u,v,g,b⟩
    let i : Check T := (u,v,w,t)
    obtain ⟨a,y,ha,hy,e⟩ := b i
    obtain ⟨c,x,hc,hx,f⟩ := p i
    exact (compare_all hd hδ r i).choose_spec.2 g h a y c x ha hy hc hx (e.trans f.symm)

end Layers
end GSH
