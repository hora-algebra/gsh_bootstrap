import GSH.PositiveForm.Occurrences
import GSH.Aperiodic.Necessity

/-!
# Counting star occurrences

A three-letter language forces two occurrences of star even with arbitrarily
nested complements. The proof strips off the star-free operands one at a
time on domains which are closed under concatenation.
-/

set_option autoImplicit false

namespace OneStar
open GSH

inductive Letter
  | a | b | c
  deriving DecidableEq, Repr

open Letter

theorem listed : Listed Letter :=
  ⟨[a,b,c],by intro x; cases x <;> simp⟩

abbrev Bits := Bool × Bool × Bool
abbrev W := Word Letter

def blank : Bits := (false,false,false)
def plus (x y : Bits) : Bits :=
  (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2 ^^ y.2.2)
local infixl:62 " ⊞ " => plus

def value : Letter → Bits
  | a => (false,false,true)
  | b => (true,false,false)
  | c => (false,true,false)

def sum : W → Bits
  | [] => blank
  | d :: w => value d ⊞ sum w

def proj (x : Bits) : Bool × Bool := (x.1,x.2.1)
def color (x : Bits) : Bool := (x.1 && x.2.1) ^^ x.2.2

/-- The first two bits count b and c, and the third counts a.
Color false means parity(a) = parity(b) * parity(c). -/
def target (i : Bool) : Lang Letter := fun w => color (sum w) = i

theorem assoc (x y z : Bits) : (x ⊞ y) ⊞ z = x ⊞ (y ⊞ z) := by
  simp [plus]

theorem comm (x y : Bits) : x ⊞ y = y ⊞ x := by
  simp [plus,Bool.xor_comm]

theorem blank_left (x : Bits) : blank ⊞ x = x := by
  simp [blank,plus]

theorem blank_right (x : Bits) : x ⊞ blank = x := by
  rw [comm,blank_left]

theorem self_plus (x : Bits) : x ⊞ x = blank := by
  simp [plus,blank]

theorem cancel (x y : Bits) : x ⊞ (x ⊞ y) = y := by
  rw [← assoc,self_plus,blank_left]

theorem cancel_right (x y : Bits) : (y ⊞ x) ⊞ x = y := by
  rw [assoc,self_plus,blank_right]

theorem sum_append (u v : W) : sum (u ++ v) = sum u ⊞ sum v := by
  induction u with
  | nil => exact (blank_left _).symm
  | cons d u ih => simp only [List.cons_append,sum,ih,assoc]

theorem sum_single (d : Letter) : sum [d] = value d := blank_right _

theorem sum_reverse (w : W) : sum w.reverse = sum w := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [List.reverse_cons,sum_append,ih,sum_single,comm]; rfl

theorem sum_onto (g : Bits) : ∃ w : W, sum w = g := by
  obtain ⟨x,y,z⟩ := g
  exact ⟨(if x then [b] else []) ++ (if y then [c] else []) ++ (if z then [a] else []),
    by cases x <;> cases y <;> cases z <;> rfl⟩

private def machine (i : Bool) : Machine Letter Bits where
  update q d := q ⊞ value d
  start := blank
  accepts q := color q = i

theorem regular (i : Bool) : Regular (target i) := by
  have finite : Listed Bits :=
    ⟨[(false,false,false),(false,false,true),(false,true,false),(false,true,true),
      (true,false,false),(true,false,true),(true,true,false),(true,true,true)],
      by rintro ⟨x,y,z⟩; cases x <;> cases y <;> cases z <;> simp⟩
  have fold (w : W) (q : Bits) : w.foldl (machine i).update q = q ⊞ sum w := by
    induction w generalizing q with
    | nil => exact (blank_right q).symm
    | cons d w ih =>
      rw [List.foldl_cons,ih]
      exact assoc q (value d) (sum w)
  refine ⟨Bits,machine i,finite,GSH.ext fun w => ?_⟩
  change color (sum w) = i ↔ color (w.foldl (machine i).update blank) = i
  rw [fold,blank_left]

abbrev pad (n : Nat) : W := List.replicate n a

/-- No nonempty suffix has sum zero. -/
def Clear (w : W) : Prop := ∀ u v : W, w = u ++ v → v ≠ [] → sum v ≠ blank

def Tail (w : W) : Prop := Clear w ∧ proj (sum w) ≠ (false,false)

def Base (n : Nat) (p : W) : Prop :=
  ∃ l w : W, Tail l.reverse ∧ p = l ++ pad n ++ w ++ pad n

def Domain (n : Nat) (w : W) : Prop :=
  ∃ p v : W, Base n p ∧ Tail v ∧ w = p ++ v

theorem contains_a {w : W} (h : Domain 1 w) : a ∈ w := by
  obtain ⟨_,v,⟨l,u,_,rfl⟩,_,rfl⟩ := h
  simp [pad]

/-! ## Color lemmas -/

theorem toggle (g : Bits) : color (g ⊞ value a) = !color g := by
  simp [color,plus,value]

theorem alt {g : Bits} (z : proj g = (false,false)) (ne : g ≠ blank) : g = value a := by
  obtain ⟨x,y,t⟩ := g
  simp [proj] at z
  obtain ⟨rfl,rfl⟩ := z
  cases t
  · exact False.elim (ne rfl)
  · rfl

theorem eq_of_proj_color (g : Bits) {x y : Bits}
    (eq : proj x = proj y) (same : color (g ⊞ x) = color (g ⊞ y)) : x = y := by
  obtain ⟨u,v,t⟩ := x
  obtain ⟨u',v',t'⟩ := y
  simp [proj] at eq
  obtain ⟨rfl,rfl⟩ := eq
  have common (p q : Bool) (h : (p ^^ (q ^^ t)) = (p ^^ (q ^^ t'))) : t = t' := by
    cases p <;> cases q <;> simp_all
  exact congrArg (fun z => (u,v,z)) (common _ _ same)

theorem joint (x y : Bits) (ne : proj x ≠ proj y) :
    proj (x ⊞ y) ≠ (false,false) := by
  intro eq
  apply ne
  simpa [proj,plus] using eq

theorem choose_letter (d : Bits) :
    ∃ j, proj (value j) ≠ (false,false) ∧ proj (value j) ≠ proj d := by
  by_cases h : proj (value b) = proj d
  · exact ⟨c, by decide, by rw [← h]; decide⟩
  · exact ⟨b, by decide, h⟩

/-- At either color one can make two simultaneous changes of color.
The two linear equations in the first two bits are independent. -/
theorem avoid (d e : Bits) (i : Bool) (hd : proj d ≠ (false,false))
    (he : proj e ≠ (false,false)) (ne : proj d ≠ proj e) :
    ∃ g, color g = i ∧ color (g ⊞ d) ≠ i ∧ color (g ⊞ e) ≠ i := by
  have check : ∀ x y z x' y' z' k : Bool,
      proj (x,y,z) ≠ (false,false) → proj (x',y',z') ≠ (false,false) →
      proj (x,y,z) ≠ proj (x',y',z') →
      ∃ u v t : Bool, color (u,v,t) = k ∧ color ((u,v,t) ⊞ (x,y,z)) ≠ k ∧
        color ((u,v,t) ⊞ (x',y',z')) ≠ k := by decide
  obtain ⟨u,v,t,h⟩ := check d.1 d.2.1 d.2.2 e.1 e.2.1 e.2.2 i hd he ne
  exact ⟨(u,v,t),h⟩

theorem color_pair (i : Bool) :
    ∃ x y, color x = i ∧ color y = i ∧ color (x ⊞ y) ≠ i := by
  cases i
  · exact ⟨value b,value c,by decide⟩
  · exact ⟨value a,value a,by decide⟩

theorem proj_pad (k : Nat) (w : W) : proj (sum (pad k ++ w)) = proj (sum w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pad,List.replicate_succ,List.cons_append,sum,← ih]
    simp [proj,value,plus,pad]

theorem sum_step (p v : W) (k : Nat) :
    sum (p ++ pad (k+1) ++ v) = sum (p ++ pad k ++ v) ⊞ value a := by
  rw [pad,List.replicate_succ',← List.append_assoc,sum_append,sum_append _ [a],
    sum_single,sum_append _ v,assoc,assoc,comm (value a)]

/-! ## Domains of agreement -/

theorem Clear.suffix {w u v : W} (h : Clear w) (eq : w = u ++ v) : Clear v := by
  intro x y split
  exact h (u ++ x) y (by rw [eq,split,List.append_assoc])

theorem Clear.prepend {w : W} {j : Letter} (h : Clear w)
    (ne : proj (value j) ≠ proj (sum w)) : Tail (j :: w) := by
  have nz : proj (sum (j :: w)) ≠ (false,false) := joint (value j) (sum w) ne
  refine ⟨?_,nz⟩
  intro u v eq full
  cases u with
  | nil =>
    change j :: w = v at eq
    rw [← eq]
    exact fun zero => nz (congrArg proj zero)
  | cons d u => exact h u v (List.cons.inj eq).2 full

theorem single_tail {j : Letter} (nz : proj (value j) ≠ (false,false)) : Tail [j] := by
  have empty : Clear [] := by
    intro u v eq ne
    exact False.elim (ne (List.append_eq_nil_iff.mp eq.symm).2)
  exact empty.prepend nz

theorem tail_b : Tail [b] := single_tail (by decide)

theorem Tail.padded {v : W} (h : Tail v) (k : Nat) : Tail (pad k ++ v) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pad,List.replicate_succ,List.cons_append]
    exact ih.1.prepend (Ne.symm ih.2)

theorem Base.grow {p : W} {n : Nat} (h : Base n p) (k : Nat) :
    Base n (p ++ pad k) := by
  obtain ⟨l,w,t,rfl⟩ := h
  refine ⟨l,w ++ pad k,t,?_⟩
  simp only [List.append_assoc,pad,List.replicate_append_replicate,Nat.add_comm n k]

theorem Base.cover (n : Nat) (v : W) (g : Bits) :
    ∃ p, Base n p ∧ sum (p ++ v) = g := by
  obtain ⟨w,hw⟩ := sum_onto (sum ([b] ++ pad n) ⊞ (g ⊞ sum (pad n ++ v)))
  refine ⟨_,⟨[b],w,tail_b,rfl⟩,?_⟩
  rw [List.append_assoc,sum_append,sum_append _ w,hw,cancel,cancel_right]

theorem Domain.allSums (n : Nat) (g : Bits) : ∃ w, Domain n w ∧ sum w = g := by
  obtain ⟨p,bp,eq⟩ := Base.cover n [b] g
  exact ⟨_,⟨p,[b],bp,tail_b,rfl⟩,eq⟩

theorem Domain.reverse {n : Nat} {u : W} (h : Domain n u) : Domain n u.reverse := by
  obtain ⟨_,v,⟨l,w,left,rfl⟩,right,rfl⟩ := h
  refine ⟨_,l.reverse,⟨v.reverse,w.reverse,by simpa using right,rfl⟩,left,?_⟩
  simp [pad,List.append_assoc]

theorem Domain.append {n : Nat} {u v : W} (hu : Domain n u) (hv : Domain n v) :
    Domain n (u ++ v) := by
  obtain ⟨_,r,⟨l,w,left,rfl⟩,_,rfl⟩ := hu
  obtain ⟨_,r',⟨l',w',_,rfl⟩,right,rfl⟩ := hv
  refine ⟨_,r',⟨l,w ++ pad n ++ r ++ l' ++ pad n ++ w',left,rfl⟩,right,?_⟩
  simp only [List.append_assoc]

theorem Domain.unpack {n k : Nat} {u : W} (h : Domain (n+k) u) :
    ∃ p v, Base n p ∧ Tail v ∧ u = p ++ pad k ++ v := by
  obtain ⟨_,v,⟨l,w,left,rfl⟩,right,rfl⟩ := h
  refine ⟨_,v,⟨l,pad k ++ w,left,rfl⟩,right,?_⟩
  have split : pad (n+k) = pad n ++ pad k := List.replicate_append_replicate.symm
  simp only [split,List.append_assoc]

theorem domain {p v : W} {n : Nat} (bp : Base n p) (tv : Tail v) :
    Domain n (p ++ v) := ⟨p,v,bp,tv,rfl⟩

section
variable {K R : Lang Letter} {n k : Nat} {i : Bool} {p v : W}

def Stable (R : Lang Letter) (k : Nat) : Prop :=
  ∀ u v, R (u ++ pad k ++ v) ↔ R (u ++ pad (k+1) ++ v)

theorem stable (h : AtMost 0 R) : ∃ k, Stable R k := by
  have copies (k : Nat) : (List.replicate k [a]).flatten = pad k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pad,List.replicate_succ,List.flatten_cons,ih]; rfl
  obtain ⟨k,hk⟩ := starFree_aperiodic h
  exact ⟨k,fun u v => by simpa only [copies] using hk u [a] v⟩

def Agree (n : Nat) (i : Bool) (K : Lang Letter) : Prop :=
  ∀ w, Domain n w → (K w ↔ target i w)

theorem Agree.noBoth (h : Agree n i K) (bp : Base n p) (tv : Tail v) (k : Nat)
    (yes : K (p ++ pad k ++ v)) (more : K (p ++ pad (k+1) ++ v)) : False := by
  have h₁ := (h _ (domain (bp.grow k) tv)).mp yes
  have h₂ := (h _ (domain (bp.grow (k+1)) tv)).mp more
  unfold target at h₁ h₂
  rw [sum_step,toggle,h₁] at h₂
  cases i <;> contradiction

theorem Agree.unstable (h : Agree n i K) (s : Stable K k) : False := by
  obtain ⟨x,_,hx,_⟩ := color_pair i
  obtain ⟨p,bp,eq⟩ := Base.cover n (pad k ++ [b]) x
  rw [← List.append_assoc] at eq
  have yes := (h _ (domain (bp.grow k) tail_b)).mpr (by unfold target; rw [eq,hx])
  exact h.noBoth bp tail_b k yes ((s p [b]).mp yes)

theorem Agree.stripUnion (h : Agree n i (either K R)) (s : Stable R k) :
    Agree (n+k) i K := by
  intro w hw
  obtain ⟨p,v,bp,tv,rfl⟩ := hw.unpack
  rw [← h _ (domain (bp.grow k) tv)]
  refine ⟨Or.inl, fun h' => h'.elim id fun r => ?_⟩
  exact False.elim (h.noBoth bp tv k h' (Or.inr ((s p v).mp r)))

theorem Agree.compl (h : Agree n i (neg K)) : Agree n (!i) K := by
  classical
  intro w hw
  have eq := h w hw
  unfold neg target at eq
  unfold target
  rw [← Decidable.not_not (p := K w),eq]
  cases color (sum w) <;> cases i <;> decide

theorem noIter (h : Agree n i (Iter K)) : False := by
  obtain ⟨x,y,cx,cy,no⟩ := color_pair i
  obtain ⟨u,du,hu⟩ := Domain.allSums n x
  obtain ⟨v,dv,hv⟩ := Domain.allSums n y
  have yu := (h u du).mpr (by unfold target; rw [hu,cx])
  have yv := (h v dv).mpr (by unfold target; rw [hv,cy])
  have both := (h _ (du.append dv)).mp (yu.append yv)
  unfold target at both
  rw [sum_append,hu,hv] at both
  exact no both

def rev (K : Lang Letter) : Lang Letter := fun w => K w.reverse

theorem rev_rev (K : Lang Letter) : rev (rev K) = K := by
  apply GSH.ext
  simp [rev]

theorem rev_join (K R : Lang Letter) : rev (join K R) = join (rev R) (rev K) := by
  apply GSH.ext
  intro w
  constructor
  · rintro ⟨u,v,hu,hv,eq⟩
    exact ⟨v.reverse,u.reverse,by simpa [rev] using hv,by simpa [rev] using hu,
      by simpa using congrArg List.reverse eq⟩
  · rintro ⟨u,v,hu,hv,rfl⟩
    exact ⟨v.reverse,u.reverse,hv,hu,List.reverse_append⟩

theorem Stable.reverse (s : Stable R k) : Stable (rev R) k := by
  intro u v
  simpa only [rev,pad,List.reverse_append,List.reverse_replicate,List.append_assoc]
    using s v.reverse u.reverse

theorem Agree.reverse (h : Agree n i K) : Agree n i (rev K) := by
  intro w hw
  simpa only [rev,target,sum_reverse] using h w.reverse hw.reverse

end

section
variable {K R : Lang Letter} {n k : Nat} {i : Bool} {p v : W} {j : Letter}

/-! ## Splitting off a star-free right operand -/

/-- A witness using a suffix extending across the whole block of a's
would survive the insertion, which changes the color. -/
theorem Agree.inside (h : Agree n i (join K R)) (s : Stable R k)
    (bp : Base n p) (tv : Tail v) (yes : join K R (p ++ pad k ++ v)) :
    ∃ u t, pad k ++ v = u ++ t ∧ K (p ++ u) ∧ R t := by
  obtain ⟨x,t,hx,ht,split⟩ := yes
  rw [List.append_assoc] at split
  rcases List.append_eq_append_iff.mp split with ⟨u,rfl,eq⟩ | ⟨u,rfl,rfl⟩
  · exact ⟨u,t,eq,hx,ht⟩
  · rw [← List.append_assoc] at ht
    exfalso
    apply h.noBoth bp tv k
    · exact ⟨x,_,hx,ht,by simp only [List.append_assoc]⟩
    · exact ⟨x,_,hx,(s u v).mp ht,by simp only [List.append_assoc]⟩

theorem split_last {u t : W} (eq : pad k ++ [j] = u ++ t) (ne : t ≠ []) :
    ∃ m d, u = pad m ∧ t = pad d ++ [j] := by
  rcases List.append_eq_append_iff.mp eq with ⟨r,rfl,hr⟩ | ⟨r,hr,rfl⟩
  · rcases List.append_eq_singleton_iff.mp hr.symm with ⟨rfl,rfl⟩ | ⟨_,bad⟩
    · exact ⟨k,0,List.append_nil _,rfl⟩
    · exact False.elim (ne bad)
  · refine ⟨min u.length k,k-u.length,?_,?_⟩
    · simpa [pad] using (congrArg (List.take u.length) hr).symm
    · have t : r = pad (k-u.length) := by
        simpa [pad] using (congrArg (List.drop u.length) hr).symm
      rw [t]

theorem Agree.casesLast (h : Agree n i (join K R)) (s : Stable R k)
    (bp : Base n p) (tv : Tail [j]) (yes : join K R (p ++ pad k ++ [j])) :
    (K (p ++ pad k ++ [j]) ∧ R []) ∨
      ∃ m d, K (p ++ pad m) ∧ R (pad d ++ [j]) ∧
        p ++ pad k ++ [j] = p ++ pad m ++ (pad d ++ [j]) := by
  obtain ⟨u,t,eq,hk,hr⟩ := h.inside s bp tv yes
  by_cases ne : t = []
  · subst t
    rw [List.append_nil] at eq
    subst u
    exact .inl ⟨by rw [List.append_assoc]; exact hk,hr⟩
  · obtain ⟨m,d,rfl,rfl⟩ := split_last eq ne
    exact .inr ⟨m,d,hk,hr,by rw [List.append_assoc,eq,List.append_assoc]⟩

theorem Agree.join_color (h : Agree n i (join K R)) (bp : Base n p) (tv : Tail v)
    (hk : K p) (hr : R v) : color (sum p ⊞ sum v) = i := by
  rw [← sum_append]
  exact (h _ (domain bp tv)).mp ⟨p,v,hk,hr,rfl⟩

end

section
variable {K R : Lang Letter} {n k : Nat} {i : Bool} {p r : W} {j : Letter}

theorem Agree.realize (h : Agree n i (join K R)) (k : Nat) (tj : Tail [j])
    {g : Bits} (hg : color g = i) :
    ∃ p, Base n p ∧ sum (p ++ pad k ++ [j]) = g ∧ join K R (p ++ pad k ++ [j]) := by
  obtain ⟨p,bp,eq⟩ := Base.cover n (pad k ++ [j]) g
  rw [← List.append_assoc] at eq
  exact ⟨p,bp,eq,(h _ (domain (bp.grow k) tj)).mpr (by unfold target; rw [eq,hg])⟩

theorem Agree.tail_add (h : Agree n i (join K R)) (bp : Base n p)
    (hk : K (p ++ [j])) (hr : R r) (cr : Clear r) (ne : proj (value j) ≠ proj (sum r)) :
    color (sum (p ++ [j]) ⊞ sum r) = i := by
  rw [← sum_append,List.append_assoc]
  exact (h _ (domain bp (cr.prepend ne)) |>.mp
    ⟨_,r,hk,hr,(List.append_assoc p [j] r).symm⟩)

/-- No right tail belongs to the right operand. Fix a competing suffix
of the form a^m j if possible, before choosing a word of the required color. -/
theorem Agree.noTail (h : Agree n i (join K R)) (s : Stable R k) (tr : Tail r)
    (hr : R r) : False := by
  obtain ⟨j,nz,ne⟩ := choose_letter (sum r)
  obtain ⟨m,choice⟩ : ∃ m, (∃ d, R (pad d ++ [j])) → R (pad m ++ [j]) := by
    by_cases some : ∃ d, R (pad d ++ [j])
    · obtain ⟨d,hd⟩ := some
      exact ⟨d,fun _ => hd⟩
    · exact ⟨0,fun e => False.elim (some e)⟩
  let τ := sum (pad m ++ [j])
  have projection : proj τ = proj (value j) := by unfold τ; rw [proj_pad,sum_single]
  have distinct : proj (sum r) ≠ proj (τ ⊞ sum r) := by
    intro eq
    have step : ∀ x y : Bool, y = (x ^^ y) → x = false := by decide
    have gone : proj τ = (false,false) := by
      simp [proj,plus] at eq
      exact Prod.ext (step _ _ eq.1) (step _ _ eq.2)
    exact nz (projection.symm.trans gone)
  have diff : proj τ ≠ proj (sum r) := by rw [projection]; exact ne
  obtain ⟨g,cg,bad,bad'⟩ := avoid (sum r) (τ ⊞ sum r) i tr.2 (joint _ _ diff) distinct
  have tj := single_tail nz
  obtain ⟨p,bp,eq,yes⟩ := h.realize k tj cg
  rcases h.casesLast s bp tj yes with ⟨hk,_⟩ | ⟨l,d,hk,hd,split⟩
  · exact bad (eq ▸ h.tail_add (bp.grow k) hk hr tr.1 ne)
  · have left := bp.grow l
    have hm := choice ⟨d,hd⟩
    have md : sum (pad d ++ [j]) = τ := by
      apply eq_of_proj_color (sum (p ++ pad l))
      · rw [projection,proj_pad,sum_single]
      · exact (h.join_color left (tj.padded d) hk hd).trans
          (h.join_color left (tj.padded m) hk hm).symm
    rw [split,sum_append,md] at eq
    have key := h.join_color left tr hk hr
    apply bad'
    rw [← eq,← assoc,cancel_right,key]

theorem Agree.emptySuffix (h : Agree n i (join K R)) (s : Stable R k) :
    R [] ∧ ∃ q, Base n q ∧ K (q ++ [b]) ∧ color (sum (q ++ [b])) = i := by
  obtain ⟨x,_,hx,_⟩ := color_pair i
  obtain ⟨p,bp,eq,yes⟩ := h.realize k tail_b hx
  rcases h.casesLast s bp tail_b yes with ⟨hk,hr⟩ | ⟨_,d,_,hd,_⟩
  · exact ⟨hr,_,bp.grow k,hk,by rw [eq,hx]⟩
  · exact False.elim (h.noTail s (tail_b.padded d) hd)

theorem Agree.noClear (h : Agree n i (join K R)) (s : Stable R k)
    (cr : Clear r) (hr : R r) : r = [] := by
  by_cases z : proj (sum r) = (false,false)
  · by_cases ne : r = []
    · exact ne
    have eq := alt z (cr [] r rfl ne)
    obtain ⟨_,q,bq,hk,cq⟩ := h.emptySuffix s
    have change := h.tail_add bq hk hr cr (by rw [z]; decide)
    rw [eq,toggle,cq] at change
    cases i <;> contradiction
  · exact False.elim (h.noTail s ⟨cr,z⟩ hr)

theorem Agree.stripRight (h : Agree n i (join K R)) (s : Stable R k) :
    Agree (n+k) i K := by
  intro w hw
  obtain ⟨p,v,bp,tv,rfl⟩ := hw.unpack
  rw [← h _ (domain (bp.grow k) tv)]
  constructor
  · intro hk
    exact ⟨_,[],hk,(h.emptySuffix s).1,(List.append_nil _).symm⟩
  · intro yes
    obtain ⟨u,t,eq,hk,hr⟩ := h.inside s bp tv yes
    have zero := h.noClear s ((tv.padded k).1.suffix eq) hr
    rw [List.append_assoc,eq,zero,List.append_nil]
    exact hk

theorem Agree.stripLeft (h : Agree n i (join R K)) (s : Stable R k) :
    Agree (n+k) i K := by
  have t := h.reverse
  rw [rev_join] at t
  simpa only [rev_rev] using (t.stripRight s.reverse).reverse

end

/-! ## Stripping the outer operations -/

theorem height_le_count {α : Type} (e : Expr α) : e.height ≤ e.starCount := by
  induction e with
  | empty | eps | atom _ => exact Nat.le_refl 0
  | compl _ ih => exact ih
  | star _ ih => exact Nat.succ_le_succ ih
  | sum _ _ ih jh | cat _ _ ih jh =>
    simp only [Expr.height,Expr.starCount]
    omega

theorem stable_of_zero {e : Expr Letter} (zero : e.starCount = 0) :
    ∃ k, Stable e.eval k :=
  stable ⟨e,zero ▸ height_le_count e,rfl⟩

theorem no_zero {e : Expr Letter} {i : Bool} {n : Nat}
    (zero : e.starCount = 0) (h : Agree n i e.eval) : False := by
  obtain ⟨_,s⟩ := stable_of_zero zero
  exact h.unstable s

/-- The lower bound only requires agreement on one of the shrinking
domains. There is no restriction on the number or depth of complements. -/
theorem lower (e : Expr Letter) (n : Nat) (i : Bool)
    (agree : ∀ w, Domain n w → (e.eval w ↔ target i w)) : 2 ≤ e.starCount := by
  change Agree n i e.eval at agree
  induction e generalizing n i with
  | empty | atom _ | eps => exact False.elim (no_zero rfl agree)
  | star e _ => exact False.elim (noIter agree)
  | compl e ih => exact ih n (!i) (Agree.compl agree)
  | sum e f ih jh =>
    change Agree n i (either e.eval f.eval) at agree
    change 2 ≤ e.starCount + f.starCount
    by_cases z : f.starCount = 0
    · obtain ⟨k,s⟩ := stable_of_zero z
      have le := ih (n+k) i (agree.stripUnion s)
      omega
    by_cases y : e.starCount = 0
    · obtain ⟨k,s⟩ := stable_of_zero y
      have flip : Agree n i (either f.eval e.eval) := fun w hw => or_comm.trans (agree w hw)
      have le := jh (n+k) i (flip.stripUnion s)
      omega
    omega
  | cat e f ih jh =>
    change Agree n i (join e.eval f.eval) at agree
    change 2 ≤ e.starCount + f.starCount
    by_cases z : f.starCount = 0
    · obtain ⟨k,s⟩ := stable_of_zero z
      have le := ih (n+k) i (agree.stripRight s)
      omega
    by_cases y : e.starCount = 0
    · obtain ⟨k,s⟩ := stable_of_zero y
      have le := jh (n+k) i (agree.stripLeft s)
      omega
    omega

theorem necessary (i : Bool) (e : Expr Letter) (eq : e.eval = target i) :
    2 ≤ e.starCount :=
  lower e 0 i (by rw [eq]; exact fun _ _ => Iff.rfl)

/-- Each color attains star count two and no expression with fewer
star occurrences defines it. -/
theorem optimal (i : Bool) :
    (∃ e : Expr Letter, e.eval = target i ∧ e.height = 1 ∧ e.starCount = 2 ∧
      e.complementCount = 2 ∧ e.complementHeight = 1) ∧
    (∀ e : Expr Letter, e.eval = target i → 2 ≤ e.starCount) :=
  ⟨two_stars listed _ (regular i),necessary i⟩

end OneStar

#check OneStar.regular
#check OneStar.lower
#check OneStar.optimal
#print axioms OneStar.regular
#print axioms OneStar.lower
#print axioms OneStar.optimal
