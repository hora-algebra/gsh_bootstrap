import GSH.PositiveForm.Occurrences
import GSH.Aperiodic.Necessity

/-!
# Two star occurrences are necessary on a binary alphabet

The color of a word is the parity of its true count, toggled if it begins and ends
in true. Every star-free right factor of a language agreeing with a color
on a sufficiently rich domain must be the singleton of the empty word.
-/

set_option autoImplicit false
namespace BinaryStar
open GSH

abbrev W := Word Bool

def odd (w : W) : Bool := decide (w.count true % 2 = 1)

def color (w : W) : Bool :=
  odd w ^^ (w.head?.getD false && w.getLast?.getD false)

def target (i : Bool) : Lang Bool := fun w => color w = i

abbrev run (k : Nat) (s : Bool) : W := List.replicate k s

/-- Presence of a contiguous factor. -/
def Has (u w : W) : Prop := ∃ x y, w = x ++ u ++ y

def Domain (n : Nat) (w : W) : Prop :=
  Has (run (n+1) true) w

theorem Domain.triple {w : W} (h : Domain 2 w) :
    ∃ x y : W, w = x ++ [true,true,true] ++ y := h

theorem listed : Listed Bool :=
  ⟨[false,true],by intro x; cases x <;> simp⟩

theorem odd_append (u v : W) : odd (u ++ v) = (odd u ^^ odd v) := by
  unfold odd
  rw [List.count_append]
  by_cases a : u.count true % 2 = 1 <;> by_cases b : v.count true % 2 = 1 <;>
    simp [a,b] <;> omega

theorem odd_step (u : W) (s : Bool) : odd (u ++ [s]) = (odd u ^^ s) := by
  rw [odd_append,show odd [s] = s by cases s <;> rfl]

private abbrev State := Option Bool × Bool × Bool

private def read (w : W) : State := (w.head?,w.getLast?.getD false,odd w)

private def machine (i : Bool) : Machine Bool State where
  update q s := (q.1.or (some s),s,q.2.2 ^^ s)
  start := (none,false,false)
  accepts q := (q.2.2 ^^ (q.1.getD false && q.2.1)) = i

theorem regular (i : Bool) : Regular (target i) := by
  let flags := [false,true]
  let first := [none,some false,some true]
  have finite : Listed State := by
    refine ⟨first.flatMap (fun f => flags.flatMap (fun s => flags.map (fun o => (f,s,o)))),?_⟩
    rintro ⟨f,s,o⟩
    exact List.mem_flatMap.mpr ⟨f,by cases f <;> simp [first] <;> rename_i b <;>
      cases b <;> simp, List.mem_flatMap.mpr ⟨s,by cases s <;> simp [flags],
      List.mem_map.mpr ⟨o,by cases o <;> simp [flags],rfl⟩⟩⟩
  have step (u : W) (s : Bool) : (machine i).update (read u) s = read (u ++ [s]) := by
    simp [machine,read,List.head?_append,odd_step]
  have fold (u v : W) : v.foldl (machine i).update (read u) = read (u ++ v) := by
    induction v generalizing u with
    | nil => simp
    | cons s v ih => rw [List.foldl_cons,step,ih,List.append_assoc]; rfl
  refine ⟨State,machine i,finite,GSH.ext fun w => ?_⟩
  change (machine i).accepts (read w) ↔ (machine i).accepts (w.foldl (machine i).update (read []))
  rw [fold,List.nil_append]

section
variable {u v w : W} {f s : Bool} {n : Nat}

theorem Domain.extend (h : Domain n w) (v : W) : Domain n (w ++ v) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨x,y ++ v,List.append_assoc ..⟩

theorem Domain.reverse (h : Domain n w) : Domain n w.reverse := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨y.reverse,x.reverse,by simp [run,List.append_assoc]⟩

theorem color_reverse (w : W) : color w.reverse = color w := by
  simp [color,odd,Bool.and_comm]

def Ends (f s : Bool) (w : W) : Prop := w.head? = some f ∧ w.getLast? = some s

/-- The final letter after appending r to a word ending in s. -/
def last (s : Bool) (r : W) : Bool := r.getLast?.getD s

theorem Ends.append (h : Ends f s u) (v : W) : Ends f (last s v) (u ++ v) := by
  simp only [Ends,List.head?_append,List.getLast?_append,h.1,h.2,
    Option.some_or,Option.or_some,last,and_self]

theorem Ends.color (h : Ends f s w) :
    BinaryStar.color w = (odd w ^^ (f && s)) := by
  simp [BinaryStar.color,h.1,h.2]

theorem last_run (s : Bool) (k : Nat) : last s (run k s) = s := by
  simp [last,run,List.getLast?_replicate]
  split <;> rfl

theorem Ends.extend (h : Ends f s w) (k : Nat) : Ends f s (w ++ run k s) := by
  simpa only [last_run] using h.append (run k s)

theorem end_at {u r : W} (s : Bool) (hs : (u ++ r).getLast? = some s) : last s r = s := by
  rw [List.getLast?_append] at hs
  unfold last
  cases hr : r.getLast? with
  | none => rfl
  | some d => rw [hr,Option.some_or] at hs; exact Option.some.inj hs

theorem rigid {r : W} (a : last false r = false) (b : last true r = true) : r = [] := by
  cases h : r.getLast? with
  | none => exact List.getLast?_eq_none_iff.mp h
  | some s => cases s <;> simp [last,h] at a b

/-- Any choice of the two endpoints and the parity occurs in the domain. -/
theorem realize (n : Nat) (f s z : Bool) : ∃ w, Domain n w ∧ Ends f s w ∧ odd w = z := by
  let p := [f] ++ run (n+1) true
  have dp : Domain n p := ⟨[f],[],(List.append_nil _).symm⟩
  have choose : ∀ a b c : Bool, ∃ d : Bool, ((a ^^ d) ^^ b) = c := by decide
  obtain ⟨d,eq⟩ := choose (odd p) s z
  exact ⟨_,(dp.extend [d]).extend [s],⟨rfl,List.getLast?_concat⟩,
    by rw [odd_step,odd_step,eq]⟩

theorem appear (n k : Nat) (f s i : Bool) :
    ∃ p, Domain n p ∧ Ends f s p ∧ target i (p ++ run k s) := by
  have choose : ∀ a b c : Bool, ∃ d : Bool, ((d ^^ a) ^^ b) = c := by decide
  obtain ⟨z,eq⟩ := choose (odd (run k s)) (f && s) i
  obtain ⟨p,dp,ep,hp⟩ := realize n f s z
  exact ⟨p,dp,ep,by unfold target; rw [(ep.extend k).color,odd_append,hp,eq]⟩

theorem exampleAt (n : Nat) (f s i : Bool) :
    ∃ w, Domain n w ∧ Ends f s w ∧ target i w := by
  simpa [run] using appear n 0 f s i

theorem Domain.unpack {k : Nat} (h : Domain (n+k) w) :
    ∃ p f v, Domain n p ∧ Ends f true p ∧ w = p ++ run k true ++ v := by
  obtain ⟨x,y,rfl⟩ := h
  let p := x ++ run (n+1) true
  have dp : Domain n p := ⟨x,[],(List.append_nil _).symm⟩
  refine ⟨p,x.head?.getD true,y,dp,⟨?_,?_⟩,?_⟩
  · simp [p,run,List.head?_append,List.head?_replicate]
  · simp [p,run,List.getLast?_append,List.getLast?_replicate]
  · have eq : n+k+1 = n+1+k := by omega
    simp [p,run,List.append_assoc,List.replicate_append_replicate,eq]

end

section
variable {K R : Lang Bool} {n k : Nat} {i f : Bool} {p : W}

def Stable (R : Lang Bool) (k : Nat) : Prop :=
  ∀ u v, R (u ++ run k true ++ v) ↔ R (u ++ run (k+1) true ++ v)

theorem stable (h : AtMost 0 R) : ∃ k, Stable R k := by
  have copies (k : Nat) : (List.replicate k [true]).flatten = run k true := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [run,List.replicate_succ,List.flatten_cons,ih]; rfl
  obtain ⟨k,hk⟩ := starFree_aperiodic h
  exact ⟨k,fun u v => by simpa only [copies] using hk u [true] v⟩

theorem Stable.final (s : Stable R k) (p : W) :
    R (p ++ run k true) ↔ R (p ++ run (k+1) true) := by
  simpa using s p []

def Agree (n : Nat) (i : Bool) (K : Lang Bool) : Prop :=
  ∀ w, Domain n w → (K w ↔ target i w)

theorem Agree.noBoth (h : Agree n i K) (dp : Domain n p) (ep : Ends f true p)
    (k : Nat) (v : W) (yes : K (p ++ run k true ++ v))
    (more : K (p ++ run (k+1) true ++ v)) : False := by
  have h₁ := (h _ ((dp.extend _).extend v)).mp yes
  have h₂ := (h _ ((dp.extend _).extend v)).mp more
  unfold target at h₁ h₂
  rw [((ep.extend k).append v).color,odd_append] at h₁
  rw [((ep.extend (k+1)).append v).color,odd_append,run,List.replicate_succ',
    ← List.append_assoc,odd_step] at h₂
  have conflict : ∀ a b c d : Bool, ((a ^^ b) ^^ c) = d →
      (((a ^^ true) ^^ b) ^^ c) = d → False := by decide
  exact conflict _ _ _ i h₁ h₂

theorem Agree.noBothFinal (h : Agree n i K) (dp : Domain n p) (ep : Ends f true p)
    (k : Nat) (yes : K (p ++ run k true)) (more : K (p ++ run (k+1) true)) : False :=
  h.noBoth dp ep k [] (by simpa using yes) (by simpa using more)

theorem Agree.unstable (h : Agree n i K) (s : Stable K k) : False := by
  obtain ⟨p,dp,ep,hp⟩ := appear n k false true i
  have yes := (h _ (dp.extend _)).mpr hp
  exact h.noBothFinal dp ep k yes ((s.final p).mp yes)

theorem Agree.stripUnion (h : Agree n i (either K R)) (s : Stable R k) :
    Agree (n+k) i K := by
  intro w hw
  obtain ⟨p,f,v,dp,ep,rfl⟩ := hw.unpack
  rw [← h _ ((dp.extend _).extend _)]
  refine ⟨Or.inl, fun h' => h'.elim id fun r => ?_⟩
  exact False.elim (h.noBoth dp ep k v h' (Or.inr ((s p v).mp r)))

theorem Agree.compl (h : Agree n i (neg K)) : Agree n (!i) K := by
  classical
  intro w hw
  have eq := h w hw
  unfold neg target at eq
  unfold target
  rw [← Decidable.not_not (p := K w),eq]
  cases color w <;> cases i <;> decide

/-- In each color two words of the domain concatenate to the opposite color. -/
theorem noIter (h : Agree n i (Iter K)) : False := by
  obtain ⟨u,du,eu,hu⟩ := realize n (!i) false i
  obtain ⟨v,dv,ev,hv⟩ := realize n false (!i) i
  have yu := (h u du).mpr (by simp [target,eu.color,hu])
  have yv := (h v dv).mpr (by simp [target,ev.color,hv])
  have both := (h _ (du.extend v)).mp (yu.append yv)
  unfold target at both
  rw [(eu.append v).color,odd_append,hu,hv] at both
  cases i <;> simp [last,ev.2] at both

def rev (K : Lang Bool) : Lang Bool := fun w => K w.reverse

theorem rev_rev (K : Lang Bool) : rev (rev K) = K := by
  apply GSH.ext
  simp [rev]

theorem rev_join (K R : Lang Bool) : rev (join K R) = join (rev R) (rev K) := by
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
  simpa only [rev,run,List.reverse_append,List.reverse_replicate,List.append_assoc]
    using s v.reverse u.reverse

theorem Agree.reverse (h : Agree n i K) : Agree n i (rev K) := by
  intro w hw
  simpa only [rev,target,color_reverse] using h w.reverse hw.reverse

end

section
variable {K R : Lang Bool} {n k : Nat} {i s : Bool}

/-! ## A star-free right factor must be the singleton of the empty word -/

/-- The left operand has both choices of initial letter at final letter s. -/
def Ready (n : Nat) (K : Lang Bool) (s : Bool) : Prop :=
  ∀ f, ∃ x, Domain n x ∧ Ends f s x ∧ K x

/-- Keeping the initial letter fixed first at false, then at true, shows
that all right operands have the same effect on the final letter s. -/
theorem Agree.constant (h : Agree n i (join K R)) (ready : Ready n K s)
    {r t : W} (hr : R r) (ht : R t) : last s r = last s t := by
  have common (f : Bool) :
      (odd r ^^ (f && last s r)) = (odd t ^^ (f && last s t)) := by
    obtain ⟨x,dx,ex,hx⟩ := ready f
    have answer (v : W) (hv : R v) :
        ((odd x ^^ odd v) ^^ (f && last s v)) = i := by
      rw [← odd_append,← (ex.append v).color]
      exact (h _ (dx.extend v)).mp ⟨_,_,hx,hv,rfl⟩
    have remove : ∀ a b c u v : Bool,
        ((a ^^ b) ^^ u) = ((a ^^ c) ^^ v) → (b ^^ u) = (c ^^ v) := by decide
    exact remove _ _ _ _ _ ((answer r hr).trans (answer t ht).symm)
  have same : odd r = odd t := by simpa using common false
  have eq := common true
  rw [same] at eq
  have remove : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b = c := by decide
  exact remove (odd t) _ _ (by simpa using eq)

/-- Any accepted word ending in s has a witnessing suffix fixing s.
Hence at a ready s all right operands must fix s. -/
theorem Agree.fixed (h : Agree n i (join K R)) (ready : Ready n K s)
    {r : W} (hr : R r) : last s r = s := by
  obtain ⟨w,dw,ew,hw⟩ := exampleAt n false s i
  obtain ⟨x,t,_,ht,rfl⟩ := (h _ dw).mpr hw
  exact (h.constant ready hr ht).trans (end_at s ew.2)

/-- On an accepted p true^k, a split using all k copies on the right
would also work for k+1. The color changes under this insertion, so the
left side of every witness must contain p. -/
theorem Agree.readyTrue (h : Agree n i (join K R)) (stableR : Stable R k) :
    Ready n K true := by
  intro f
  obtain ⟨p,dp,ep,hp⟩ := appear n k f true i
  have yes := (h _ (dp.extend _)).mpr hp
  obtain ⟨x,r,hx,hr,split⟩ := yes
  rcases List.append_eq_append_iff.mp split with ⟨u,rfl,eq⟩ | ⟨u,rfl,rfl⟩
  · have form : u = run u.length true := (List.replicate_eq_append_iff.mp eq).2.1
    refine ⟨_,dp.extend u,?_,hx⟩
    rw [form]
    exact ep.extend _
  · exfalso
    apply h.noBothFinal dp ep k
    · exact ⟨x,_,hx,hr,List.append_assoc ..⟩
    · exact ⟨x,_,hx,(stableR.final u).mp hr,List.append_assoc ..⟩

/-- At this point every nonempty right operand ends in true.
A successful word ending in false therefore uses the empty suffix. -/
theorem Agree.readyFalse (h : Agree n i (join K R)) (ready : Ready n K true) :
    Ready n K false ∧ R [] := by
  have build (f : Bool) : (∃ x, Domain n x ∧ Ends f false x ∧ K x) ∧ R [] := by
    obtain ⟨w,dw,ew,hw⟩ := exampleAt n f false i
    obtain ⟨x,r,hx,hr,rfl⟩ := (h _ dw).mpr hw
    have empty := rigid (end_at false ew.2) (h.fixed ready hr)
    subst r
    rw [List.append_nil] at dw ew
    exact ⟨⟨x,dw,ew,hx⟩,hr⟩
  exact ⟨fun f => (build f).1,(build false).2⟩

theorem Agree.onlyEmpty (h : Agree n i (join K R)) (stableR : Stable R k) :
    ∀ r, R r ↔ r = [] := by
  have ready := h.readyTrue stableR
  obtain ⟨other,eps⟩ := h.readyFalse ready
  intro r
  exact ⟨fun hr => rigid (h.fixed other hr) (h.fixed ready hr),fun eq => eq ▸ eps⟩

theorem Agree.stripRight (h : Agree n i (join K R)) (stableR : Stable R k) :
    Agree n i K := by
  intro w hw
  rw [← h w hw]
  simp [join,h.onlyEmpty stableR]

theorem Agree.stripLeft (h : Agree n i (join R K)) (stableR : Stable R k) :
    Agree n i K := by
  have t := h.reverse
  rw [rev_join] at t
  simpa only [rev_rev] using (t.stripRight stableR.reverse).reverse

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

theorem stable_of_zero {e : Expr Bool} (zero : e.starCount = 0) :
    ∃ k, Stable e.eval k :=
  stable ⟨e,zero ▸ height_le_count e,rfl⟩

theorem no_zero {e : Expr Bool} {i : Bool} {n : Nat}
    (zero : e.starCount = 0) (h : Agree n i e.eval) : False := by
  obtain ⟨_,s⟩ := stable_of_zero zero
  exact h.unstable s

/-- The lower bound only requires agreement on one of the shrinking
domains. There is no restriction on the number or depth of complements. -/
theorem lower (e : Expr Bool) (n : Nat) (i : Bool)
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
      have le := ih n i (agree.stripRight s)
      omega
    by_cases y : e.starCount = 0
    · obtain ⟨k,s⟩ := stable_of_zero y
      have le := jh n i (agree.stripLeft s)
      omega
    omega

theorem necessary (i : Bool) (e : Expr Bool) (eq : e.eval = target i) :
    2 ≤ e.starCount :=
  lower e 0 i (by rw [eq]; exact fun _ _ => Iff.rfl)

/-- Each color attains star count two and no expression with fewer
star occurrences defines it. -/
theorem optimal (i : Bool) :
    (∃ e : Expr Bool, e.eval = target i ∧ e.height = 1 ∧ e.starCount = 2 ∧
      e.complementCount = 2 ∧ e.complementHeight = 1) ∧
    (∀ e : Expr Bool, e.eval = target i → 2 ≤ e.starCount) :=
  ⟨two_stars listed _ (regular i),necessary i⟩

end BinaryStar

#check BinaryStar.regular
#check BinaryStar.lower
#check BinaryStar.optimal
#print axioms BinaryStar.regular
#print axioms BinaryStar.necessary
#print axioms BinaryStar.optimal
