import TokenSwap

/-!
# A successful step never decreases the LP share value

For every successful handler the quantity
`effectiveA · effectiveB / (lpSupply + MINIMUM_LIQUIDITY)²` is non-decreasing:

* a deposit clamps the offered amounts to the pool's ratio, so each side mints at most
  its proportional share;
* a withdrawal's payout is floored, so the pool keeps the remainder;
* a swap passes the handler's own constant-product check and leaves the LP supply
  untouched;
* an admin fee claim moves exactly the owed amounts from the vaults to the admin,
  leaving the effective reserves and the LP supply unchanged.

Each case is reduced to a pure arithmetic core (`share_deposit`, `share_withdraw`,
`share_keep`), proved for every `Nat` without any assumptions on the numbers.
-/

namespace TokenSwap

/-- Core deposit arithmetic: minting `L` LP at most the proportional share of each side
(`L · effA ≤ useA · supply`, `L · effB ≤ useB · supply`) never lowers the per-share
effective product. -/
theorem share_deposit (supply effA effB useA useB L : Nat)
    (hLA : L * effA ≤ useA * supply) (hLB : L * effB ≤ useB * supply) :
    effA * effB * (supply + L) ^ 2 ≤ (effA + useA) * (effB + useB) * supply ^ 2 := by
  have h1 : (supply + L) * effA ≤ supply * (effA + useA) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm supply useA]
    omega
  have h2 : (supply + L) * effB ≤ supply * (effB + useB) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm supply useB]
    omega
  have h := Nat.mul_le_mul h1 h2
  calc effA * effB * (supply + L) ^ 2
      = (supply + L) * effA * ((supply + L) * effB) := by
          simp [Nat.pow_two, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ supply * (effA + useA) * (supply * (effB + useB)) := h
    _ = (effA + useA) * (effB + useB) * supply ^ 2 := by
          simp [Nat.pow_two, Nat.mul_comm, Nat.mul_left_comm]

/-- Core withdrawal arithmetic: paying out `outA`/`outB` at most the proportional share
(`outA · supply ≤ amount · effA`, `outB · supply ≤ amount · effB`) never lowers the
per-share effective product. -/
theorem share_withdraw (supply effA effB outA outB amount : Nat)
    (houtA : outA * supply ≤ amount * effA) (houtB : outB * supply ≤ amount * effB) :
    effA * effB * (supply - amount) ^ 2 ≤ (effA - outA) * (effB - outB) * supply ^ 2 := by
  have houtA' : effA * amount ≥ outA * supply := by
    rw [Nat.mul_comm effA amount]; exact houtA
  have houtB' : effB * amount ≥ outB * supply := by
    rw [Nat.mul_comm effB amount]; exact houtB
  have h1 : effA * (supply - amount) ≤ (effA - outA) * supply := by
    rw [Nat.sub_mul, Nat.mul_sub]; omega
  have h2 : effB * (supply - amount) ≤ (effB - outB) * supply := by
    rw [Nat.sub_mul, Nat.mul_sub]; omega
  have h := Nat.mul_le_mul h1 h2
  calc effA * effB * (supply - amount) ^ 2
      = effA * (supply - amount) * (effB * (supply - amount)) := by
          simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (effA - outA) * supply * ((effB - outB) * supply) := h
    _ = (effA - outA) * (effB - outB) * supply ^ 2 := by
          simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Core swap arithmetic: the LP supply is untouched, so a non-decreasing effective product
is enough. -/
theorem share_keep (supply effA effB effA' effB' : Nat) (hk : effA * effB ≤ effA' * effB') :
    effA * effB * supply ^ 2 ≤ effA' * effB' * supply ^ 2 :=
  Nat.mul_le_mul_right _ hk

/-- The two per-side mint bounds of a deposit whose LP mint is the `min` of the proportional
shares. -/
theorem min_div_bounds (uA uB S eA eB : Nat) :
    min (uA * S / eA) (uB * S / eB) * eA ≤ uA * S ∧
      min (uA * S / eA) (uB * S / eB) * eB ≤ uB * S := by
  constructor
  · calc min (uA * S / eA) (uB * S / eB) * eA
        ≤ (uA * S / eA) * eA := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      _ ≤ uA * S := Nat.div_mul_le_self _ _
  · calc min (uA * S / eA) (uB * S / eB) * eB
        ≤ (uB * S / eB) * eB := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      _ ≤ uB * S := Nat.div_mul_le_self _ _

/-- Core deposit arithmetic in the exact shape a successful `deposit_liquidity` produces:
the LP mint is the `min` of the two proportional shares. -/
theorem share_deposit_min (S eA eB uA uB : Nat) :
    eA * eB * (S + min (uA * S / eA) (uB * S / eB)) ^ 2 ≤
      (eA + uA) * (eB + uB) * S ^ 2 := by
  obtain ⟨hA, hB⟩ := min_div_bounds uA uB S eA eB
  exact share_deposit S eA eB uA uB _ hA hB

/-- A successful deposit mints at most the LP each offered side supports at the pool's
current ratio. -/
theorem depositLiquidity_lp_share (pool pool' : Pool) (depositor depositor' : Wallet)
    (amountA amountB minimumLpOut : Nat) (hp : pool.Inv)
    (h : depositLiquidity pool depositor amountA amountB minimumLpOut = .ok (pool', depositor')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  simp only [Pool.effectiveA, Pool.effectiveB] at *
  unfold depositLiquidity depositAndMint at h
  ok_facts h
  case inl =>
    try subst pool'
    have hmain := share_deposit_min (pool.lpSupply + MINIMUM_LIQUIDITY)
      (pool.vaultA - pool.owedA) (pool.vaultB - pool.owedB) amountA
      (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA))
    have h1 : pool.vaultA + amountA - pool.owedA = (pool.vaultA - pool.owedA) + amountA := by omega
    have h2 : pool.vaultB + amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) - pool.owedB
        = (pool.vaultB - pool.owedB) + amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) := by
      rw [Nat.add_comm pool.vaultB (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA)),
        Nat.add_sub_assoc oB,
        Nat.add_comm (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA)) (pool.vaultB - pool.owedB)]
    have h3 : pool.lpSupply + min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
          (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) *
            (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) + MINIMUM_LIQUIDITY
        = pool.lpSupply + MINIMUM_LIQUIDITY +
          min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) *
              (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) := by omega
    rw [h1, h2, h3]
    exact hmain
  case inr =>
    try subst pool'
    have hmain := share_deposit_min (pool.lpSupply + MINIMUM_LIQUIDITY)
      (pool.vaultA - pool.owedA) (pool.vaultB - pool.owedB)
      (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB)) amountB
    have h1 : pool.vaultA + amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) - pool.owedA
        = (pool.vaultA - pool.owedA) + amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) := by
      rw [Nat.add_comm pool.vaultA (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB)),
        Nat.add_sub_assoc oA,
        Nat.add_comm (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB)) (pool.vaultA - pool.owedA)]
    have h2 : pool.vaultB + amountB - pool.owedB = (pool.vaultB - pool.owedB) + amountB := by omega
    have h3 : pool.lpSupply + min (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) *
            (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
          (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) + MINIMUM_LIQUIDITY
        = pool.lpSupply + MINIMUM_LIQUIDITY +
          min (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) *
              (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
            (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)) := by omega
    rw [h1, h2, h3]
    exact hmain

/-- A successful withdrawal pays out at most the proportional share of each effective
reserve. -/
theorem withdrawLiquidity_lp_share (pool pool' : Pool) (provider provider' : Wallet)
    (amount minimumAOut minimumBOut : Nat) (hp : pool.Inv)
    (h : withdrawLiquidity pool provider amount minimumAOut minimumBOut = .ok (pool', provider')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  simp only [Pool.effectiveA, Pool.effectiveB] at *
  unfold withdrawLiquidity at h
  ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    have houtA : (amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY)) *
        (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ amount * (pool.vaultA - pool.owedA) :=
      Nat.div_mul_le_self _ _
    have houtB : (amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY)) *
        (pool.lpSupply + MINIMUM_LIQUIDITY) ≤ amount * (pool.vaultB - pool.owedB) :=
      Nat.div_mul_le_self _ _
    have hmain := share_withdraw (pool.lpSupply + MINIMUM_LIQUIDITY)
      (pool.vaultA - pool.owedA) (pool.vaultB - pool.owedB)
      (amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY))
      (amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY)) amount houtA houtB
    have h1 : pool.lpSupply - amount + MINIMUM_LIQUIDITY =
        pool.lpSupply + MINIMUM_LIQUIDITY - amount := by omega
    have h2 : pool.vaultA - (amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY)) - pool.owedA
        = (pool.vaultA - pool.owedA) -
          (amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY)) := by
      rw [Nat.sub_sub, Nat.sub_sub,
        Nat.add_comm pool.owedA (amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY))]
    have h3 : pool.vaultB - (amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY)) - pool.owedB
        = (pool.vaultB - pool.owedB) -
          (amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY)) := by
      rw [Nat.sub_sub, Nat.sub_sub,
        Nat.add_comm pool.owedB (amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY))]
    rw [h1, h2, h3]
    exact hmain

/-- A successful swap leaves the LP supply untouched and passes the handler's own
constant-product check. -/
theorem swapTokens_lp_share (config : Config) (pool pool' : Pool) (trader trader' : Wallet)
    (inputIsA : Bool) (input minimumOutput : Nat)
    (h : swapTokens config pool trader inputIsA input minimumOutput = .ok (pool', trader')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  unfold swapTokens at h
  cases inputIsA <;> ok_facts h
  all_goals
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    exact Nat.mul_le_mul_right _ (by omega)

/-- A successful admin fee claim moves exactly the owed amounts from the vaults to the
admin: the effective reserves and the LP supply are untouched. -/
theorem claimAdminFees_lp_share (pool pool' : Pool) (admin admin' : Wallet) (hp : pool.Inv)
    (h : claimAdminFees pool admin = .ok (pool', admin')) :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  simp only [Pool.effectiveA, Pool.effectiveB] at *
  unfold claimAdminFees at h
  ok_facts h
  all_goals
    try subst pool'
    simp only [Nat.sub_zero]
    first | rw [show pool.vaultA - pool.owedA = pool.vaultA from by omega] | skip
    first | rw [show pool.vaultB - pool.owedB = pool.vaultB from by omega] | skip
    omega

end TokenSwap

open TokenSwap in
/-- **A successful model step never decreases the effective reserve product per squared total
LP supply.** -/
theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' a b m h => exact depositLiquidity_lp_share pool pool' w w' a b m hp h
  | withdraw w w' a ma mb h => exact withdrawLiquidity_lp_share pool pool' w w' a ma mb hp h
  | swap w w' d i m h => exact swapTokens_lp_share config pool pool' w w' d i m h
  | claim w w' h => exact claimAdminFees_lp_share pool pool' w w' hp h
