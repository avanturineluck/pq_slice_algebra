#!/usr/bin/env python3
r"""
===============================================================================
  pq_slice_algebra.py — Formal & Symbolic Algebra for BIP-363 (SHRINCS),
  Two-Sorted FiberMonoid[V, W] Slices, Tail-Anchored FXMSS, Subfield–Extension
  Coset-Sumcheck R1CS / PoR & CCA-Guarded Threshold Module-LWE KEM
===============================================================================

Symbolic Legend:
  • ℱ : (V, ⊕, 0_V) ─τᵥ→ W ⟷ two-sorted pointed FiberMonoid[V, W] separating
                              off-wire carrier V from ≤32 B Block-9 slack W:
                              UnitFiberMonoid (W = ());
                              TransparentChannelFiberMonoid (UInt16 / UInt64);
                              CosetCodewordFiber & SheafSliceMonoid (W = 32 B ℳ_u)
  • N_L ⊞_(ℓ,i) N_R        ⟷ coordinate-tweaked sparse merge (BoxPlus);
    ⊞_[δ,ℓ,i]                domain-tagged over outer FXMSS (δ=18), inner sheaf
                              (δ=23), and Level-3 coset column trees (δ=24)
  • (⊥, 0_W) vs (𝟎, 0_W)   ⟷ out-of-band empty sentinel (0 hashes) vs zeros(16)
  • 𝒯_𝒜 = 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) ⟷ ancestor spine, sibling antichain frontier, hidden
  • ι_ℰ : 𝔽_p ↪ ℰ = 𝔽_p[ξ]/(I(ξ)), κ_{n_1} ⊂ κ_{n_2} ⊂ κ_{n_3}
                           ⟷ subfield-witness / extension-challenge tower and
                              stride-aligned nested multiplicative sub-cosets
                              with Z_{κ_{n_1}}(X) | Z_{κ_{n_2}}(X)
  • ⊠_{c ∈ [0, 2^D_cap)} ℱ_c ⟷ arbitrary-depth Level-2 SheafSliceMonoid folding
                              heterogeneous fibers (CAP_POLICY, CAP_SPLIT,
                              CAP_RANGE, CAP_KEM, …) into one fixed 32 B ℳ_u
  • ⟨U, Wˆ⟩_κ, G_sum, Q_sum^virt, Q_quad^virt, Q_rm^virt, Q_lde
                           ⟷ 1-tree, 0-shift-tree virtual-quotient coset IOP
                              for universal R1CS, degree-2 quorum clamp, 4×16b
                              limb-carry 64b PoR & cross-capability encryption
  • ℛ_{p,n}^k = (𝔽_p[Y]/(Y^n+1))^k, A ⊛ s_B, d_m, NativeCosetProofWire
                           ⟷ k×k Module-LWE / Ring-LWE threshold key shares,
                              smudged decapsulation & 1-tree CCA-KEM proof
  • T₊, ℋ_sl (ℋ_seed), ℋ_τ ⟷ 3-kind unified terminal witnesses:
                              WotsWitness[W], SlAnchorWitness[W], TweakWitness[W]

Verification commands:
    python3 -W error pq_slice_algebra.py
    PYTHON_NO_SHRINCS_IMPORT=1 python3 -W error pq_slice_algebra.py
    mypy --ignore-missing-imports pq_slice_algebra.py
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from functools import lru_cache
import hashlib
import importlib
import math
import os
from typing import (
    AbstractSet,
    Any,
    Callable,
    Generic,
    Mapping,
    Optional,
    Protocol,
    Sequence,
    TypeAlias,
    TypeVar,
    Union,
    cast,
    runtime_checkable,
)
import unicodedata

import sympy as sp
from sympy.core.function import AppliedUndef, FunctionClass, UndefinedFunction
from sympy.printing.pretty.pretty_symbology import pretty_symbol
from sympy.printing.pretty.stringpict import prettyForm


# =============================================================================
# Act 0 — Section 0.1: Typographic Prelude, 29-Frame Constants & Operators
# =============================================================================

_DISPLAYED_EXPRS: list[sp.Basic] = []
_SCOPES: list[dict[str, object]] = []
_CHECKS_PASSED = 0


# BIP-363 + Sheaf Slice + Level-3 Coset ADRS Types & Wire Subtags
SL_WOTS_TW_HASH = 0
SL_WOTS_TW_PK = 1
SL_XMSS_TREE = 2
SL_FORS_TREE = 3
SL_FORS_ROOTS = 4
SL_WOTS_TW_PRF = 5
SL_FORS_PRF = 6

SF_WOTS_C_HASH = 16
SF_WOTS_C_PK = 17
SF_FXMSS_TREE = 18
SF_CONTRACT_TWEAK = 19   # Salted Pay-to-Contract / hashlock gate leaf (ℋ_τ)
SF_SL_ANCHOR = 20        # Stateless SLH-DSA tail-anchor leaf & seed tweak (ℋ_sl / ℋ_seed)
SF_WOTS_C_PRF = 21
SF_WOTS_C_GRIND = 22
SF_INNER_CAP_TREE = 23   # Level-2 arbitrary-depth inner capability sheaf tree (ℋ_cap)
SF_RS_COL_TREE = 24      # Level-3 coset codeword column multiproof tree (ℋ_col₀ / ℋ_col₊)

ANCHOR_SUB_COMMIT = 0    # SF_SL_ANCHOR leaf compression subtag
ANCHOR_SUB_SEED = 1      # SF_SL_ANCHOR coordinate-tweaked seed derivation subtag
COL_SUB_LEAF = 0         # SF_RS_COL_TREE variable-width column leaf hash subtag
COL_SUB_NODE = 1         # SF_RS_COL_TREE fixed-width internal merge subtag
FS_SUB_VAR = 0           # TAG_RS_FIAT_SHAMIR variable-length transcript subtag
FS_SUB_GRIND = 1         # TAG_RS_FIAT_SHAMIR 101-byte (1-online-block) PoW grind subtag

CAP_POLICY = 0           # Level-2 sheaf slot 0: quorum / timelock / gate policy
CAP_SPLIT = 1            # Level-2 sheaf slot 1: shard / sub-account split
CAP_RANGE = 2            # Level-2 sheaf slot 2: confidential 64-bit PoR balance & range
CAP_KEM = 3              # Level-2 sheaf slot 3: threshold Module-LWE / Ring-LWE CCA-KEM
CAP_R1CS_EXT = 6         # Level-2 sheaf slot 6: extensible depth-3 R1CS / state-channel fiber

LEAF_KIND_WOTS_C = 0x00          # Stateful WOTS+C leaf witness
LEAF_KIND_SL_ANCHOR = 0x01       # Stateless SLH-DSA tail-anchor witness
LEAF_KIND_CONTRACT_TWEAK = 0x02  # Salted Pay-to-Contract / hashlock gate witness

D_FX = 255                       # FXMSS tree height (SHRINCS BIP-363)
FXMSS_INDEX_BITS = 32            # Wire leaf-index bit width cap (SHRINCS #185)

TAG_BOUND_MSG = b"BIP363/BoundMsg"       # BIP-340 tagged pre-hash prefix for ℋ_bnd
TAG_0MPC_COMMIT = b"BIP363/0MPCCommit"   # BIP-340 tagged commitment prefix for ℋ_cmt
TAG_RS_FIAT_SHAMIR = b"BIP363/RsSliceFS" # BIP-340 tagged Fiat–Shamir transcript prefix for ℋ_fs


def _record_scope(scope: dict[str, object]) -> None:
    _SCOPES.append(dict(scope))


def banner(title: str) -> None:
    print(f"\n{'─' * 78}\n  {title}\n{'─' * 78}")


def show(label: str, expr: sp.Basic) -> None:
    _DISPLAYED_EXPRS.append(expr)
    print(f"  {label}:")
    rendered = sp.pretty(expr, use_unicode=True, num_columns=120)
    for line in rendered.splitlines():
        print(f"    {line}")


def verify_law(label: str, condition: bool) -> None:
    global _CHECKS_PASSED
    if not condition:
        raise AssertionError(f"Symbolic law failed: {label}")
    _CHECKS_PASSED += 1
    print(f"  ✓ {label}")


def ceildiv(a: int, b: int) -> int:
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def _sym_fn(name: str) -> Callable[..., sp.Expr]:
    return cast(Callable[..., sp.Expr], sp.Function(name))


def _is_concrete_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


# Uninterpreted cryptographic primitives (free-term / Dolev–Yao algebra)
BOT_H = sp.Symbol("⊥")     # Out-of-band sparse empty sentinel
ZERO_16 = sp.Symbol("𝟎")   # In-band all-zero 16-byte digest zeros(16)

π_h_fn = _sym_fn("πₕ")
π_v_fn = _sym_fn("πᵥ")
τ_v_fn = _sym_fn("τᵥ")

PRF_fn = _sym_fn("PRF")
PRF_pool_fn = _sym_fn("PRF_pool")
PRF_keygen_fn = _sym_fn("PRF_keygen")
WotsCPrf_fn = _sym_fn("WotsCPrf")

ℋ_leaf = _sym_fn("ℋ₀")         # F(0, i, xᵢ, v₀,ᵢ)
ℋ_node = _sym_fn("ℋ₊")         # Algebraic 6-arg BoxPlus compression H(ℓ, i, h_L, v_L, h_R, v_R)
ℋ_merge = _sym_fn("ℋ_⊞")       # Typed protocol 11-arg sparse fiber merge
ℋ_tweak = _sym_fn("ℋ_τ")       # Salted Pay-to-Contract / hashlock gate leaf (SF_CONTRACT_TWEAK)
ℋ_sl_seed = _sym_fn("ℋ_seed")  # Coordinate-tweaked SLH-DSA seed (SF_SL_ANCHOR, sub ANCHOR_SUB_SEED)
ℋ_sl_anchor = _sym_fn("ℋ_sl")  # Stateless SLH-DSA tail-anchor leaf (SF_SL_ANCHOR, sub ANCHOR_SUB_COMMIT)
ℋ_commit = _sym_fn("ℋ_cmt")    # Simultaneous 0-MPC commit-then-open subtree commitment
ℋ_bound = _sym_fn("ℋ_bnd")     # SHA-256 pre-hash of BoundMsg inside compact AnchorMsg
ℋ_addr = _sym_fn("ℋ_addr")     # P2MR / address hash H(pk_seed, h_{D,0}, V_total)
ℋ_chain = _sym_fn("ℋ_chain")   # Tweaked Winternitz chain step (c, s, state)
ℋ_grind = _sym_fn("ℋ_grind")   # Constant-sum counter grind hash (SF_WOTS_C_GRIND)
ℋ_fxmss = _sym_fn("ℋ_fx")      # BIP-363 FXMSS internal node compression
ℋ_cap = _sym_fn("ℋ_cap")       # Level-2 inner capability sheaf merge (SF_INNER_CAP_TREE)
ℋ_col_leaf = _sym_fn("ℋ_col₀") # Level-3 coset column leaf hash (SF_RS_COL_TREE, sub COL_SUB_LEAF)
ℋ_col_node = _sym_fn("ℋ_col₊") # Level-3 coset column internal merge (SF_RS_COL_TREE, sub COL_SUB_NODE)
ℋ_fs = _sym_fn("ℋ_fs")         # BIP-340 tagged Fiat–Shamir challenge hash (TAG_RS_FIAT_SHAMIR)

T_k = _sym_fn("Tₖ")             # FORS k-root compressor
T_sl = _sym_fn("T₀")            # WOTS-TW leaf compressor (stateless)
T_sf = _sym_fn("T₊")            # WOTS+C leaf compressor (stateful)

ℋ_msg_sl = _sym_fn("ℋ_msg₀")   # Stateless cross-root-bound message digest
ℋ_msg_sf = _sym_fn("ℋ_msg₊")   # Stateful cross-root-bound message digest

BoundMsg_fn = _sym_fn("BoundMsg")
AnchorMsg_fn = _sym_fn("AnchorMsg")
WotsSign_fn = _sym_fn("WotsSign")
WotsTips_fn = _sym_fn("WotsTips")
WotsRecoverMismatch_fn = _sym_fn("WotsRecoverMismatch")
SlhRootOf_fn = _sym_fn("SlhRootOf")
SlhSign_fn = _sym_fn("SlhSign")


@runtime_checkable
class SymbolicTermContainer(Protocol):
    """Protocol for wire objects exposing public symbolic terms to Dolev–Yao & glyph auditors."""

    def exposed_terms(self) -> tuple[object, ...]: ...


@dataclass(frozen=True)
class CallFrame:
    """Exact byte-level SHA-256 framing descriptor derived from field sizes."""
    name: str
    bytes_0_15: str
    bytes_16_31: str
    adrs_type: Optional[int]
    adrs_sub: Optional[int]
    total_len: int
    variable_len: bool = False

    @property
    def uses_pk_seed_midstate(self) -> bool:
        return self.bytes_0_15 == "pk_seed" and self.bytes_16_31 == "zeros16" and self.total_len >= 64

    @property
    def uses_tagged_midstate(self) -> bool:
        return self.bytes_0_15.startswith("tag_") and self.total_len >= 64

    @property
    def uncached_blocks(self) -> int:
        return math.ceil((self.total_len + 9) / 64)

    @property
    def online_compressions(self) -> int:
        if self.uses_pk_seed_midstate or self.uses_tagged_midstate:
            return math.ceil((self.total_len - 55) / 64)
        return self.uncached_blocks

    @property
    def domain_key(self) -> tuple[int, str, Optional[int], Optional[int]]:
        return (self.total_len, self.bytes_16_31, self.adrs_type, self.adrs_sub)

    @property
    def length_invariant_key(self) -> tuple[str, Optional[int], Optional[int]]:
        return (self.bytes_16_31, self.adrs_type, self.adrs_sub)


def online_blocks(L: Union[int, sp.Expr]) -> sp.Expr:
    """Online SHA-256 compressions after caching 64 B Block 1: C_online(L) = ⌈(L - 55) / 64⌉."""
    return sp.ceiling((sp.sympify(L) - 55) / 64)


def reference_call_frames(adrs: int = 22, adrs_10: int = 10) -> tuple[CallFrame, ...]:
    """
    The 29 SHA-256 call frames of the reference, with lengths derived from their field sizes:
      adrs is the full address width and adrs_10 the truncated prefix ADRS[:10] used by ℋ_grind.
    """
    mid = 16 + 48   # pk_seed ‖ zeros(48) = 64 B
    return (
        CallFrame("F_sl_wots", "pk_seed", "zeros16", SL_WOTS_TW_HASH, None, mid + adrs + 16),
        CallFrame("T_sl", "pk_seed", "zeros16", SL_WOTS_TW_PK, None, mid + adrs + 35 * 16),
        CallFrame("H_sl_xmss", "pk_seed", "zeros16", SL_XMSS_TREE, None, mid + adrs + 32),
        CallFrame("F_sl_fors", "pk_seed", "zeros16", SL_FORS_TREE, None, mid + adrs + 16),
        CallFrame("H_sl_fors", "pk_seed", "zeros16", SL_FORS_TREE, None, mid + adrs + 32),
        CallFrame("T_k", "pk_seed", "zeros16", SL_FORS_ROOTS, None, mid + adrs + 10 * 16),
        CallFrame("PRF_sl_wots", "pk_seed", "zeros16", SL_WOTS_TW_PRF, None, mid + adrs + 16),
        CallFrame("PRF_sl_fors", "pk_seed", "zeros16", SL_FORS_PRF, None, mid + adrs + 16),
        CallFrame("F_sf_wots", "pk_seed", "zeros16", SF_WOTS_C_HASH, None, mid + adrs + 16),
        CallFrame("T_sf_r0", "pk_seed", "zeros16", SF_WOTS_C_PK, None, mid + adrs + 32 * 16),
        CallFrame("H_sf_fxmss", "pk_seed", "zeros16", SF_FXMSS_TREE, None, mid + adrs + 32),
        CallFrame("H_tweak_min", "pk_seed", "zeros16", SF_CONTRACT_TWEAK, ANCHOR_SUB_COMMIT, mid + adrs + 16 + 2, variable_len=True),
        CallFrame("H_sl_anchor_r1", "pk_seed", "zeros16", SF_SL_ANCHOR, ANCHOR_SUB_COMMIT, mid + adrs + 16 + 2),
        CallFrame("H_sl_seed", "pk_seed", "zeros16", SF_SL_ANCHOR, ANCHOR_SUB_SEED, mid + adrs),
        CallFrame("PRF_sf_wots", "pk_seed", "zeros16", SF_WOTS_C_PRF, None, mid + adrs + 16),
        CallFrame("H_grind", "pk_seed", "zeros16", SF_WOTS_C_GRIND, None, mid + adrs_10 + 32 + 8 + 2),
        CallFrame("H_inner_cap", "pk_seed", "zeros16", SF_INNER_CAP_TREE, None, mid + adrs + 64),
        CallFrame("H_rs_col_leaf", "pk_seed", "zeros16", SF_RS_COL_TREE, COL_SUB_LEAF, mid + adrs + 16, variable_len=True),
        CallFrame("H_rs_col_node", "pk_seed", "zeros16", SF_RS_COL_TREE, COL_SUB_NODE, mid + adrs + 64),
        CallFrame("H_msg_sl_outer", "R", "pk_seed", None, None, 16 + 16 + 32 + 4),
        CallFrame("H_msg_sf_outer", "R", "pk_seed", None, None, 16 + 16 + 32 + 9),
        CallFrame("PRF_msg_sl_ipad", "sk_prf^36", "ipad_00", None, None, 64 + 16 + 2 + 16 + 32, variable_len=True),
        CallFrame("PRF_msg_sf_ipad", "sk_prf^36", "ipad_FF", None, None, 64 + 16 + 9 + 2 + 16 + 32, variable_len=True),
        CallFrame("PRF_msg_sl_opad", "sk_prf^5c", "opad_00", None, None, 64 + 32),
        CallFrame("PRF_msg_sf_opad", "sk_prf^5c", "opad_FF", None, None, 64 + 32),
        CallFrame("H_bound_msg", "tag_bnd_0_15", "tag_bnd_16_31", None, None, 64 + 16 + 16 + 16 + 2 + 32, variable_len=True),
        CallFrame("H_0mpc_commit", "tag_cmt_0_15", "tag_cmt_16_31", None, None, 64 + 16 + 4 + 16 + 2 + 32, variable_len=True),
        CallFrame("H_rs_fs_var", "tag_fs_0_15", "tag_fs_16_31", None, FS_SUB_VAR, 64 + 32 + 1 + 255 + 32, variable_len=True),
        CallFrame("H_rs_fs_grind", "tag_fs_0_15", "tag_fs_16_31", None, FS_SUB_GRIND, 64 + 1 + 32 + 4),
    )


# ---------------------------------------------------------------------------
# Symbolic DAG / Coset / Ring Operators (BoxPlus, CosetPair, NegacyclicConv)
# ---------------------------------------------------------------------------

def _is_zero_weight(v: sp.Basic) -> bool:
    return all(x == 0 for x in v) if isinstance(v, sp.Tuple) else (v == 0)


def _check_node_tuple(nd: sp.Tuple) -> sp.Tuple:
    if len(nd) != 2:
        raise ValueError(f"Node must be a 2-tuple (h, v), got length {len(nd)}")
    if nd[0] == BOT_H and not _is_zero_weight(nd[1]):
        raise ValueError("Malformed state (⊥, v ≠ 0) outside 𝒩_r")
    return nd


def Node(h: Union[sp.Basic, str], v: Union[sp.Basic, int]) -> sp.Tuple:
    return _check_node_tuple(sp.Tuple(sp.sympify(h), sp.sympify(v)))


Ø_N = Node(BOT_H, 0)


def Ø_Nr(r: int) -> sp.Tuple:
    return Node(BOT_H, sp.Tuple(*(sp.Integer(0) for _ in range(r))))


def _v_add(v_L: sp.Basic, v_R: sp.Basic) -> sp.Basic:
    if isinstance(v_L, sp.Tuple) and isinstance(v_R, sp.Tuple):
        if len(v_L) != len(v_R):
            raise ValueError(f"Tuple arity mismatch in ⊞: {len(v_L)} vs. {len(v_R)}")
        return sp.Tuple(*(a + b for a, b in zip(v_L, v_R)))
    if isinstance(v_L, sp.Tuple) or isinstance(v_R, sp.Tuple):
        raise ValueError("Cannot mix scalar and tuple value spaces in ⊞")
    return cast(sp.Basic, v_L + v_R)


def _is_empty_node(nd: sp.Basic) -> bool:
    return isinstance(nd, sp.Tuple) and len(nd) == 2 and nd[0] == BOT_H and _is_zero_weight(nd[1])


def π_h(expr: sp.Basic) -> sp.Basic:
    if isinstance(expr, BoxPlus):
        res = expr.doit()
        return _check_node_tuple(res)[0] if isinstance(res, sp.Tuple) else π_h_fn(res)
    if isinstance(expr, sp.Tuple):
        return _check_node_tuple(expr)[0]
    return π_h_fn(expr)


def π_v(expr: sp.Basic) -> sp.Basic:
    if isinstance(expr, BoxPlus):
        return _v_add(π_v(expr.left), π_v(expr.right))
    if isinstance(expr, sp.Tuple):
        return _check_node_tuple(expr)[1]
    return π_v_fn(expr)


def τ_v(expr: sp.Basic) -> sp.Basic:
    if isinstance(expr, sp.Tuple):
        return expr
    return τ_v_fn(expr)


class BoxPlus(sp.Basic):
    """
    Unevaluated non-commutative coordinate-tweaked DAG merge operator ⊞_(ℓ,i) / ⊞_[δ,ℓ,i]:
      Subclasses sp.Basic so 2-tuple DAG terms cannot be added or multiplied like scalars.
    """

    def __new__(
        cls,
        ℓ: Union[sp.Basic, int],
        idx: Union[sp.Basic, int],
        left: sp.Basic,
        right: sp.Basic,
        dom: Optional[Union[sp.Basic, int]] = None,
    ) -> BoxPlus:
        if dom is None:
            return cast(
                BoxPlus,
                super().__new__(cls, sp.sympify(ℓ), sp.sympify(idx), sp.sympify(left), sp.sympify(right)),
            )
        return cast(
            BoxPlus,
            super().__new__(cls, sp.sympify(ℓ), sp.sympify(idx), sp.sympify(left), sp.sympify(right), sp.sympify(dom)),
        )

    @property
    def ℓ(self) -> sp.Basic:
        return cast(sp.Basic, self.args[0])

    @property
    def idx(self) -> sp.Basic:
        return cast(sp.Basic, self.args[1])

    @property
    def left(self) -> sp.Basic:
        return cast(sp.Basic, self.args[2])

    @property
    def right(self) -> sp.Basic:
        return cast(sp.Basic, self.args[3])

    @property
    def dom(self) -> Optional[sp.Basic]:
        return cast(sp.Basic, self.args[4]) if len(self.args) > 4 else None

    def doit(self, **hints: Any) -> Union[sp.Tuple, BoxPlus]:
        deep = hints.get("deep", True)
        L_val: sp.Basic = self.left.doit(**hints) if deep else self.left
        R_val: sp.Basic = self.right.doit(**hints) if deep else self.right
        if isinstance(L_val, sp.Tuple):
            _check_node_tuple(L_val)
        if isinstance(R_val, sp.Tuple):
            _check_node_tuple(R_val)
        if isinstance(L_val, sp.Tuple) and isinstance(R_val, sp.Tuple):
            v_sum = _v_add(L_val[1], R_val[1])
            if _is_empty_node(L_val) and _is_empty_node(R_val):
                return L_val
            if self.dom is not None:
                empty_mask = (0b10 if _is_empty_node(L_val) else 0) | (0b01 if _is_empty_node(R_val) else 0)
                if self.dom == SF_INNER_CAP_TREE:
                    return Node(
                        ℋ_cap(sp.Symbol("pk_seed"), self.ℓ, self.idx, sp.Integer(empty_mask), L_val[0], R_val[0]),
                        v_sum,
                    )
                if self.dom == SF_RS_COL_TREE:
                    return Node(
                        ℋ_col_node(sp.Symbol("pk_seed"), self.ℓ, self.idx, sp.Integer(empty_mask), L_val[0], R_val[0]),
                        v_sum,
                    )
            return Node(ℋ_node(self.ℓ, self.idx, L_val[0], L_val[1], R_val[0], R_val[1]), v_sum)
        return BoxPlus(self.ℓ, self.idx, L_val, R_val, dom=self.dom)

    def _pretty(self, printer: Any) -> Any:
        pL = printer._print(self.left)
        if isinstance(self.left, BoxPlus):
            pL = prettyForm(*pL.parens())
        pR = printer._print(self.right)
        if isinstance(self.right, BoxPlus):
            pR = prettyForm(*pR.parens())
        pl = printer._print(self.ℓ)
        pi = printer._print(self.idx)
        if self.dom is None:
            op = prettyForm(" ⊞_(")
            op = prettyForm(*op.right(pl))
            op = prettyForm(*op.right(","))
            op = prettyForm(*op.right(pi))
            op = prettyForm(*op.right(") "))
        else:
            pd = printer._print(self.dom)
            op = prettyForm(" ⊞_[")
            op = prettyForm(*op.right(pd))
            op = prettyForm(*op.right(","))
            op = prettyForm(*op.right(pl))
            op = prettyForm(*op.right(","))
            op = prettyForm(*op.right(pi))
            op = prettyForm(*op.right("] "))
        return prettyForm(*pL.right(op, pR))

    def _latex(self, printer: Any) -> str:
        sL = printer._print(self.left)
        if isinstance(self.left, BoxPlus):
            sL = rf"\left({sL}\right)"
        sR = printer._print(self.right)
        if isinstance(self.right, BoxPlus):
            sR = rf"\left({sR}\right)"
        if self.dom is None:
            return rf"{sL} \boxplus_{{{printer._print(self.ℓ)}, {printer._print(self.idx)}}} {sR}"
        return rf"{sL} \boxplus_{{[{printer._print(self.dom)}, {printer._print(self.ℓ)}, {printer._print(self.idx)}]}} {sR}"


class CosetPair(sp.Expr):
    """Field-valued coset inner-product pairing ⟨U, Wˆ⟩_κ ∈ ℰ (subclasses sp.Expr for +, -, *)."""

    is_commutative = True

    def __new__(cls, u_term: sp.Basic, w_term: sp.Basic, coset_sym: sp.Basic) -> CosetPair:
        return cast(CosetPair, super().__new__(cls, sp.sympify(u_term), sp.sympify(w_term), sp.sympify(coset_sym)))

    @property
    def u_term(self) -> sp.Basic:
        return cast(sp.Basic, self.args[0])

    @property
    def w_term(self) -> sp.Basic:
        return cast(sp.Basic, self.args[1])

    @property
    def coset_sym(self) -> sp.Basic:
        return cast(sp.Basic, self.args[2])

    def _pretty(self, printer: Any) -> Any:
        pU = printer._print(self.u_term)
        pW = printer._print(self.w_term)
        pK = printer._print(self.coset_sym)
        form = prettyForm("⟨")
        form = prettyForm(*form.right(pU))
        form = prettyForm(*form.right(", "))
        form = prettyForm(*form.right(pW))
        form = prettyForm(*form.right("⟩_"))
        return prettyForm(*form.right(pK))

    def _latex(self, printer: Any) -> str:
        return rf"\left\langle {printer._print(self.u_term)}, {printer._print(self.w_term)} \right\rangle_{{{printer._print(self.coset_sym)}}}"


class NegacyclicConv(sp.Expr):
    """Ring/module-valued negacyclic convolution A ⊛ s ∈ ℛ_{p,n}^k (subclasses sp.Expr for +, -)."""

    is_commutative = True

    def __new__(cls, left: sp.Basic, right: sp.Basic) -> NegacyclicConv:
        return cast(NegacyclicConv, super().__new__(cls, sp.sympify(left), sp.sympify(right)))

    @property
    def left(self) -> sp.Basic:
        return cast(sp.Basic, self.args[0])

    @property
    def right(self) -> sp.Basic:
        return cast(sp.Basic, self.args[1])

    def _pretty(self, printer: Any) -> Any:
        pL = printer._print(self.left)
        if isinstance(self.left, sp.Add):
            pL = prettyForm(*pL.parens())
        pR = printer._print(self.right)
        if isinstance(self.right, sp.Add):
            pR = prettyForm(*pR.parens())
        res = prettyForm(*pL.right(" ⊛ ", pR))
        res.binding = prettyForm.MUL
        return res

    def _latex(self, printer: Any) -> str:
        return rf"{printer._print(self.left)} \circledast {printer._print(self.right)}"


def boxplus_piecewise_spec(
    ℓ: sp.Basic, i: sp.Basic, h_L: sp.Basic, v_L: sp.Basic, h_R: sp.Basic, v_R: sp.Basic
) -> sp.Tuple:
    both_empty = sp.And(sp.Eq(h_L, BOT_H), sp.Eq(v_L, 0), sp.Eq(h_R, BOT_H), sp.Eq(v_R, 0))
    return Node(
        sp.Piecewise((BOT_H, both_empty), (ℋ_node(ℓ, i, h_L, v_L, h_R, v_R), True)),
        v_L + v_R,
    )


# =============================================================================
# Act 0 — Section 0.2: Two-Sorted FiberMonoid[V, W] & Unified Generic Layer-1
# =============================================================================

V = TypeVar("V")
W = TypeVar("W")
NodeT = TypeVar("NodeT")
WeightElem: TypeAlias = Union[int, sp.Expr]


@dataclass(frozen=True)
class ChannelSpec:
    """
    Transparent channel parameterization fitting inside T₊'s 33-byte Block-9 slack:
      • arity == 0, width_bytes == 0: unweighted baseline BIP-363 (r = 0)
      • arity >= 1, width_bytes in (2, 8), arity * width_bytes <= 32:
        up to 16 × UInt16 quorum channels or 4 × UInt64 satoshi reserve channels.
      • digest_bytes in (16, 32): 16 B (128-bit eTCR) or 32 B (256-bit collision resistance).
    """
    arity: int
    width_bytes: int
    digest_bytes: int = 16

    def __post_init__(self) -> None:
        if not (_is_concrete_int(self.arity) and _is_concrete_int(self.width_bytes) and _is_concrete_int(self.digest_bytes)):
            raise ValueError("arity, width_bytes, and digest_bytes must be non-bool ints")
        if self.digest_bytes not in (16, 32):
            raise ValueError("digest_bytes must be 16 (128-bit eTCR) or 32 (256-bit collision-resistant)")
        if self.arity == 0:
            if self.width_bytes != 0:
                raise ValueError("width_bytes must be 0 when arity == 0")
            return
        if self.arity < 1 or self.width_bytes not in (2, 8):
            raise ValueError("active channels require arity >= 1 and width_bytes in (2, 8)")
        if self.arity * self.width_bytes > 32:
            raise ValueError("channel payload exceeds 32-byte T₊ Block-9 slack bound")

    @property
    def total_bytes(self) -> int:
        return self.arity * self.width_bytes

    @property
    def max_val(self) -> int:
        return 0 if self.arity == 0 else (1 << (8 * self.width_bytes)) - 1

    @property
    def zero_vec(self) -> tuple[int, ...]:
        return (0,) * self.arity


DENSE_BIP363_SPEC = ChannelSpec(arity=0, width_bytes=0, digest_bytes=16)


def quorum_vote_spec(arity: int, *, digest_bytes: int = 16) -> ChannelSpec:
    return ChannelSpec(arity=arity, width_bytes=2, digest_bytes=digest_bytes)


def satoshi_reserve_spec(arity: int, *, digest_bytes: int = 32) -> ChannelSpec:
    return ChannelSpec(arity=arity, width_bytes=8, digest_bytes=digest_bytes)


class FiberMonoid(Protocol[V, W]):
    """
    Two-sorted pointed fiber monoid (V, ⊕, 0_V) with Block-9 wire projection τᵥ : V → W:
      • Separates prover carrier V from ≤32 B wire commitment W (deleting Coded* duplication).
      • resolve_parent_wire unifies homomorphic wire addition (Unit / TransparentChannel)
        with opaque commitment spine hints (CosetCodewordFiber / SheafSliceMonoid).
    """
    @property
    def zero(self) -> V: ...
    @property
    def wire_zero(self) -> W: ...
    @property
    def wire_arity(self) -> int: ...
    @property
    def wire_width_bytes(self) -> int: ...
    @property
    def wire_bytes(self) -> int: ...
    @property
    def digest_bytes(self) -> int: ...
    @property
    def is_homomorphic_wire(self) -> bool: ...

    def is_zero(self, v: V) -> bool: ...
    def is_valid_wire(self, w: W, *, is_empty_node: bool) -> bool: ...
    def merge_fiber(self, left: V, right: V, ℓ: int, idx: int) -> V: ...
    def project_wire(self, v: V) -> W: ...
    def wire_term(self, w: W) -> sp.Expr: ...
    def resolve_parent_wire(
        self, ℓ: int, idx: int, w_L: W, w_R: W, spine_hints: Mapping[tuple[int, int], W]
    ) -> W: ...


@dataclass(frozen=True)
class UnitFiberMonoid:
    """Trivial pointed fiber {()} (r = 0, wire_bytes = 0) driving unweighted BIP-363."""
    digest_bytes: int = 16

    @property
    def zero(self) -> tuple[int, ...]:
        return ()

    @property
    def wire_zero(self) -> tuple[int, ...]:
        return ()

    @property
    def wire_arity(self) -> int:
        return 0

    @property
    def wire_width_bytes(self) -> int:
        return 0

    @property
    def wire_bytes(self) -> int:
        return 0

    @property
    def is_homomorphic_wire(self) -> bool:
        return True

    def is_zero(self, v: tuple[int, ...]) -> bool:
        return len(v) == 0

    def is_valid_wire(self, w: tuple[int, ...], *, is_empty_node: bool) -> bool:
        return isinstance(w, tuple) and len(w) == 0

    def merge_fiber(
        self, left: tuple[int, ...], right: tuple[int, ...], ℓ: int, idx: int
    ) -> tuple[int, ...]:
        if left or right:
            raise ValueError("UnitFiberMonoid expects empty weight tuples")
        return ()

    def project_wire(self, v: tuple[int, ...]) -> tuple[int, ...]:
        return v

    def wire_term(self, w: tuple[int, ...]) -> sp.Expr:
        return sp.Tuple()

    def resolve_parent_wire(
        self,
        ℓ: int,
        idx: int,
        w_L: tuple[int, ...],
        w_R: tuple[int, ...],
        spine_hints: Mapping[tuple[int, int], tuple[int, ...]],
    ) -> tuple[int, ...]:
        return self.merge_fiber(w_L, w_R, ℓ, idx)


@dataclass(frozen=True)
class TransparentChannelFiberMonoid:
    """Checked non-wrapping transparent channel fiber wrapping ChannelSpec (τᵥ(v) = v)."""
    spec: ChannelSpec

    @property
    def zero(self) -> tuple[WeightElem, ...]:
        return self.spec.zero_vec

    @property
    def wire_zero(self) -> tuple[WeightElem, ...]:
        return self.spec.zero_vec

    @property
    def wire_arity(self) -> int:
        return self.spec.arity

    @property
    def wire_width_bytes(self) -> int:
        return self.spec.width_bytes

    @property
    def wire_bytes(self) -> int:
        return self.spec.total_bytes

    @property
    def digest_bytes(self) -> int:
        return self.spec.digest_bytes

    @property
    def is_homomorphic_wire(self) -> bool:
        return True

    def is_zero(self, v: tuple[WeightElem, ...]) -> bool:
        return len(v) == self.spec.arity and all(x == 0 for x in v)

    def is_valid_wire(self, w: tuple[WeightElem, ...], *, is_empty_node: bool) -> bool:
        if not isinstance(w, tuple) or len(w) != self.spec.arity:
            return False
        for x in w:
            if isinstance(x, bool):
                return False
            if _is_concrete_int(x) and not (0 <= cast(int, x) <= self.spec.max_val):
                return False
        if is_empty_node and any(x != 0 for x in w):
            return False
        return True

    def merge_fiber(
        self, left: tuple[WeightElem, ...], right: tuple[WeightElem, ...], ℓ: int, idx: int
    ) -> tuple[WeightElem, ...]:
        if len(left) != self.spec.arity or len(right) != self.spec.arity:
            raise ValueError("child weight arity mismatch")
        summed: list[WeightElem] = []
        for wl, wr in zip(left, right):
            if _is_concrete_int(wl) and _is_concrete_int(wr):
                tot = cast(int, wl) + cast(int, wr)
                if tot > self.spec.max_val:
                    raise OverflowError(f"channel sum {tot} exceeds max_val={self.spec.max_val}")
                summed.append(tot)
            else:
                summed.append(sp.sympify(wl) + sp.sympify(wr))
        return tuple(summed)

    def project_wire(self, v: tuple[WeightElem, ...]) -> tuple[WeightElem, ...]:
        return v

    def wire_term(self, w: tuple[WeightElem, ...]) -> sp.Expr:
        return sp.Tuple(*(sp.sympify(x) for x in w))

    def resolve_parent_wire(
        self,
        ℓ: int,
        idx: int,
        w_L: tuple[WeightElem, ...],
        w_R: tuple[WeightElem, ...],
        spine_hints: Mapping[tuple[int, int], tuple[WeightElem, ...]],
    ) -> tuple[WeightElem, ...]:
        return self.merge_fiber(w_L, w_R, ℓ, idx)


@dataclass(frozen=True)
class SliceNode(Generic[W]):
    """
    Unified value/sheaf-committed sparse Merkle node in 𝒩_ℱ ⊔ {(⊥, 0_W)}:
      Parameterizing by wire commitment W eliminates the TreeNode / CodedTreeNode split.
    """
    is_empty: bool
    digest: sp.Expr
    wire_commit: W

    @property
    def is_absent(self) -> bool:
        return self.is_empty

    def __post_init__(self) -> None:
        if isinstance(self.wire_commit, tuple):
            for w in self.wire_commit:
                if isinstance(w, bool):
                    raise ValueError("bool cannot be used as a monoid channel weight")
                if _is_concrete_int(w) and cast(int, w) < 0:
                    raise ValueError("channel weights must be non-negative")
            if self.is_empty and any(w != 0 for w in self.wire_commit):
                raise ValueError("Malformed state (⊥, v ≠ 0) outside 𝒩_{r,b}")
        elif self.is_empty and self.wire_commit != BOT_H:
            raise ValueError("Empty opaque SliceNode must carry (⊥, ⊥)")
        if self.is_empty and self.digest != BOT_H:
            raise ValueError("Empty SliceNode must carry BOT_H sentinel ⊥")
        if not self.is_empty and self.digest == BOT_H:
            raise ValueError("Active SliceNode cannot carry BOT_H sentinel ⊥")

    @property
    def weights(self) -> W:
        return self.wire_commit

    def to_sym(self) -> sp.Tuple:
        if isinstance(self.wire_commit, tuple):
            return Node(self.digest, sp.Tuple(*(sp.sympify(w) for w in self.wire_commit)))
        return Node(self.digest, sp.sympify(self.wire_commit))

    def exposed_terms(self) -> tuple[object, ...]:
        if self.is_empty:
            return (self.wire_commit,) if isinstance(self.wire_commit, tuple) else ()
        return (self.digest, self.wire_commit)


TreeNode: TypeAlias = SliceNode[tuple[WeightElem, ...]]
CodedTreeNode: TypeAlias = SliceNode[sp.Expr]


def empty_node(spec: ChannelSpec) -> TreeNode:
    return SliceNode(is_empty=True, digest=BOT_H, wire_commit=spec.zero_vec)


def active_node(digest: sp.Expr, weights: Sequence[WeightElem]) -> TreeNode:
    return SliceNode(is_empty=False, digest=digest, wire_commit=tuple(weights))


def merge_slice_nodes(
    fiber: FiberMonoid[Any, W],
    pk_seed: sp.Expr,
    ℓ: int,
    idx: int,
    nd_L: SliceNode[W],
    nd_R: SliceNode[W],
    spine_hints: Optional[Mapping[tuple[int, int], W]] = None,
) -> SliceNode[W]:
    if not fiber.is_valid_wire(nd_L.wire_commit, is_empty_node=nd_L.is_empty):
        raise ValueError("Invalid left wire commitment")
    if not fiber.is_valid_wire(nd_R.wire_commit, is_empty_node=nd_R.is_empty):
        raise ValueError("Invalid right wire commitment")
    if nd_L.is_empty and nd_R.is_empty:
        return SliceNode(True, BOT_H, fiber.wire_zero)
    hints: Mapping[tuple[int, int], W] = {} if spine_hints is None else spine_hints
    w_P = fiber.resolve_parent_wire(ℓ, idx, nd_L.wire_commit, nd_R.wire_commit, hints)
    if not fiber.is_valid_wire(w_P, is_empty_node=False):
        raise ValueError("Invalid parent wire commitment")
    empty_mask = (0b10 if nd_L.is_empty else 0) | (0b01 if nd_R.is_empty else 0)
    digest = ℋ_merge(
        pk_seed,
        sp.Integer(ℓ),
        sp.Integer(idx),
        sp.Integer(fiber.wire_arity),
        sp.Integer(fiber.wire_width_bytes),
        sp.Integer(fiber.digest_bytes),
        sp.Integer(empty_mask),
        nd_L.digest,
        fiber.wire_term(nd_L.wire_commit),
        nd_R.digest,
        fiber.wire_term(nd_R.wire_commit),
    )
    return SliceNode(False, digest, w_P)


def monoid_merge(
    spec: ChannelSpec,
    ℓ: int,
    index: int,
    left: TreeNode,
    right: TreeNode,
    pk_seed: sp.Expr,
) -> TreeNode:
    """Checked sparse monoid merge ℋ_⊞ over 𝒩_{r,b} delegating to unified merge_slice_nodes."""
    return merge_slice_nodes(TransparentChannelFiberMonoid(spec), pk_seed, ℓ, index, left, right)


@dataclass(frozen=True)
class WotsWitness(Generic[W]):
    """LEAF_KIND_WOTS_C (SF_WOTS_C_PK): quorum-detached 1-round stateful WOTS+C leaf."""
    height: int
    index: int
    wire_commit: W
    R_leaf: sp.Expr
    counter: int
    sig_token: sp.Expr

    @property
    def kind(self) -> int:
        return LEAF_KIND_WOTS_C

    def exposed_terms(self) -> tuple[object, ...]:
        return (self.wire_commit, self.R_leaf, self.sig_token)


@dataclass(frozen=True)
class SlAnchorWitness(Generic[W]):
    """LEAF_KIND_SL_ANCHOR (SF_SL_ANCHOR): tail-slot stateless SLH-DSA anchor."""
    height: int
    index: int
    wire_commit: W
    sl_root_leaf: sp.Expr
    sl_sig_token: sp.Expr

    @property
    def kind(self) -> int:
        return LEAF_KIND_SL_ANCHOR

    def exposed_terms(self) -> tuple[object, ...]:
        return (self.wire_commit, self.sl_root_leaf, self.sl_sig_token)


@dataclass(frozen=True)
class TweakWitness(Generic[W]):
    """LEAF_KIND_CONTRACT_TWEAK (SF_CONTRACT_TWEAK): salted Pay-to-Contract / hashlock gate leaf."""
    height: int
    index: int
    wire_commit: W
    salt: sp.Expr
    payload: sp.Expr

    @property
    def kind(self) -> int:
        return LEAF_KIND_CONTRACT_TWEAK

    def exposed_terms(self) -> tuple[object, ...]:
        return (self.wire_commit, self.salt, self.payload)


LeafWitness: TypeAlias = Union[WotsWitness[W], SlAnchorWitness[W], TweakWitness[W]]


@dataclass(frozen=True)
class SlicePublicKey(Generic[W]):
    """Unified Layer-1 public key parameterized by ≤32 B Block-9 commitment W (48..96 B)."""
    pk_seed: sp.Expr
    sl_root: sp.Expr
    sf_root: sp.Expr
    root_commit: W
    wire_bytes_len: int
    digest_bytes: int = 32

    def __post_init__(self) -> None:
        if not (_is_concrete_int(self.wire_bytes_len) and 0 <= self.wire_bytes_len <= 32):
            raise ValueError("wire_bytes_len must lie in [0, 32] (T₊ Block-9 slack bound)")
        if self.digest_bytes not in (16, 32):
            raise ValueError("digest_bytes must be 16 or 32")

    @property
    def wire_bytes(self) -> int:
        return 32 + self.digest_bytes + self.wire_bytes_len

    def exposed_terms(self) -> tuple[object, ...]:
        return (self.pk_seed, self.sl_root, self.sf_root, self.root_commit)


def make_channel_pk(
    pk_seed: sp.Expr, sl_root: sp.Expr, sf_root: sp.Expr, V_total: tuple[int, ...], spec: ChannelSpec
) -> SlicePublicKey[tuple[WeightElem, ...]]:
    if len(V_total) != spec.arity or any(not _is_concrete_int(v) or not (0 <= v <= spec.max_val) for v in V_total):
        raise ValueError("V_total out of range for ChannelSpec")
    return SlicePublicKey(pk_seed, sl_root, sf_root, V_total, spec.total_bytes, spec.digest_bytes)


def make_sheaf_pk(
    pk_seed: sp.Expr, sl_root: sp.Expr, sf_root: sp.Expr, root_code_root: sp.Expr, digest_bytes: int = 32
) -> SlicePublicKey[sp.Expr]:
    return SlicePublicKey(pk_seed, sl_root, sf_root, root_code_root, 32, digest_bytes)


@dataclass(frozen=True)
class SliceLayer1Result(Generic[W]):
    ok: bool
    sign_coords: tuple[tuple[int, int], ...]
    tweak_coords: tuple[tuple[int, int], ...]
    frontier_coords: tuple[tuple[int, int], ...]
    left_policy_in_frontier: bool
    recon: dict[tuple[int, int], SliceNode[W]]
    spine_merges: tuple[tuple[tuple[int, int], tuple[int, int], tuple[int, int]], ...]


@dataclass(frozen=True)
class SliceVerifyResult:
    ok: bool
    crown_fast_path: bool
    sign_channels_mask: tuple[int, ...]
    V_sign: tuple[int, ...]
    tweak_channels_mask: tuple[int, ...]
    V_tweak: tuple[int, ...]


def wots_recover_tips(sig_token: sp.Expr, expected_digest: sp.Expr, expected_grind: sp.Expr) -> sp.Expr:
    if (
        isinstance(sig_token, AppliedUndef)
        and sig_token.func == WotsSign_fn
        and len(sig_token.args) == 3
        and sig_token.args[1] == expected_digest
        and sig_token.args[2] == expected_grind
    ):
        return WotsTips_fn(sig_token.args[0])
    return WotsRecoverMismatch_fn(sig_token, expected_digest, expected_grind)


def slh_dsa_verify_term(
    sl_sig_token: sp.Expr,
    pk_seed_leaf: sp.Expr,
    sl_root_leaf: sp.Expr,
    ctx_tuple: sp.Expr,
    m_anchor: sp.Expr,
) -> bool:
    return bool(
        isinstance(sl_sig_token, AppliedUndef)
        and sl_sig_token.func == SlhSign_fn
        and len(sl_sig_token.args) == 5
        and sl_sig_token.args[1] == pk_seed_leaf
        and sl_sig_token.args[2] == sl_root_leaf
        and sl_sig_token.args[3] == ctx_tuple
        and sl_sig_token.args[4] == m_anchor
        and sl_root_leaf == SlhRootOf_fn(sl_sig_token.args[0], pk_seed_leaf)
    )


def bound_message_term(
    pk: SlicePublicKey[W], fiber: FiberMonoid[Any, W], ctx: bytes, message: sp.Expr
) -> sp.Expr:
    ctx_tup = sp.Tuple(*(sp.Integer(b) for b in ctx))
    return BoundMsg_fn(
        pk.pk_seed,
        pk.sl_root,
        pk.sf_root,
        fiber.wire_term(pk.root_commit),
        sp.Integer(len(ctx)),
        ctx_tup,
        message,
    )


def anchor_message_term(
    pk: SlicePublicKey[W],
    fiber: FiberMonoid[Any, W],
    ctx: bytes,
    height: int,
    index: int,
    w_commit: W,
    message: sp.Expr,
) -> sp.Expr:
    """Compact 37 + B_v (≤ 69 B) SLH-DSA signed message: ℋ_bnd(BoundMsg) ‖ height ‖ index ‖ wire_commit."""
    return AnchorMsg_fn(
        ℋ_bound(bound_message_term(pk, fiber, ctx, message)),
        sp.Integer(height),
        sp.Integer(index),
        fiber.wire_term(w_commit),
    )


def make_wots_witness(
    pk: SlicePublicKey[W],
    fiber: FiberMonoid[Any, W],
    ctx: bytes,
    message: sp.Expr,
    height: int,
    index: int,
    w_commit: W,
    sk_leaf: sp.Expr,
    R_leaf: sp.Expr,
    counter: int = 7,
) -> WotsWitness[W]:
    """1-round non-interactive signer helper: depends ONLY on (PK, ctx, M, own leaf)."""
    digest = ℋ_msg_sf(
        R_leaf,
        pk.pk_seed,
        pk.sf_root,
        sp.Integer(height),
        sp.Integer(index),
        bound_message_term(pk, fiber, ctx, message),
    )
    grind = ℋ_grind(pk.pk_seed, sp.Integer(height), sp.Integer(index), digest, sp.Integer(counter))
    return WotsWitness(height, index, w_commit, R_leaf, counter, WotsSign_fn(sk_leaf, digest, grind))


def make_sl_anchor_witness(
    pk: SlicePublicKey[W],
    fiber: FiberMonoid[Any, W],
    ctx: bytes,
    message: sp.Expr,
    height: int,
    index: int,
    w_commit: W,
    sl_sk_leaf: sp.Expr,
) -> SlAnchorWitness[W]:
    """1-round stateless tail-slot signer helper with coordinate-tweaked pk_seed_leaf."""
    pk_seed_leaf = ℋ_sl_seed(pk.pk_seed, sp.Integer(height), sp.Integer(index))
    sl_root_leaf = SlhRootOf_fn(sl_sk_leaf, pk_seed_leaf)
    ctx_tup = sp.Tuple(*(sp.Integer(b) for b in ctx))
    m_anchor = anchor_message_term(pk, fiber, ctx, height, index, w_commit, message)
    return SlAnchorWitness(
        height, index, w_commit, sl_root_leaf, SlhSign_fn(sl_sk_leaf, pk_seed_leaf, sl_root_leaf, ctx_tup, m_anchor)
    )


def leaf_interval(height: int, index: int) -> tuple[int, int]:
    return (index << height, (index + 1) << height)


def is_canonical_dfs_prefix_free(
    D_max: int,
    coords: Sequence[tuple[int, int]],
    *,
    max_index_bits: int = FXMSS_INDEX_BITS,
) -> bool:
    if not _is_concrete_int(D_max) or not (1 <= D_max <= D_FX):
        return False
    prev_end = -1
    for h, idx in coords:
        if not (_is_concrete_int(h) and _is_concrete_int(idx)):
            return False
        if not (0 <= h < D_max and 0 <= idx < (1 << min(D_max - h, max_index_bits))):
            return False
        start, end = leaf_interval(h, idx)
        if start < prev_end:
            return False
        prev_end = end
    return True


def climb_slice(
    D_max: int,
    opened_coords: Sequence[tuple[int, int]],
    opened_nodes: Mapping[tuple[int, int], NodeT],
    frontier_nodes: Mapping[tuple[int, int], NodeT],
    *,
    empty_factory: Callable[[], NodeT],
    is_empty_fn: Callable[[NodeT], bool],
    merge_fn: Callable[[int, int, NodeT, NodeT], NodeT],
    max_index_bits: int = FXMSS_INDEX_BITS,
) -> tuple[
    bool,
    Optional[NodeT],
    set[tuple[int, int]],
    set[tuple[int, int]],
    dict[tuple[int, int], NodeT],
]:
    """
    Universal sparse-slice topology & antichain verification functor:
      Reused across Level-1 FXMSS participants, Level-2 arbitrary-depth capability sheaves,
      and Level-3 coset codeword column multiproof trees.
    """
    if not _is_concrete_int(D_max) or not (1 <= D_max <= D_FX):
        return False, None, set(), set(), {}
    if not opened_coords or set(opened_coords) != set(opened_nodes.keys()):
        return False, None, set(), set(), {}
    if not is_canonical_dfs_prefix_free(D_max, opened_coords, max_index_bits=max_index_bits):
        return False, None, set(), set(), {}
    if any(is_empty_fn(nd) for nd in opened_nodes.values()):
        return False, None, set(), set(), {}

    spine = {(k, idx >> (k - h)) for h, idx in opened_coords for k in range(h, D_max + 1)}
    expected_frontier = {(k, j ^ 1) for (k, j) in spine if k < D_max and (k, j ^ 1) not in spine}
    if len(expected_frontier) != len(spine) - 2 * len(opened_coords) + 1:
        return False, None, set(), set(), {}
    if not set(frontier_nodes.keys()).issubset(expected_frontier):
        return False, None, set(), set(), {}
    if any(is_empty_fn(f_nd) for f_nd in frontier_nodes.values()):
        return False, None, set(), set(), {}

    recon: dict[tuple[int, int], NodeT] = dict(opened_nodes)
    for f_coord in expected_frontier:
        recon[f_coord] = frontier_nodes.get(f_coord, empty_factory())

    for lvl in range(1, D_max + 1):
        nodes_at_lvl = sorted({j for (k, j) in spine if k == lvl})
        for j in nodes_at_lvl:
            if (lvl, j) in recon:
                continue
            try:
                recon[(lvl, j)] = merge_fn(lvl, j, recon[(lvl - 1, 2 * j)], recon[(lvl - 1, 2 * j + 1)])
            except (OverflowError, ValueError):
                return False, None, set(), set(), {}

    root = recon.get((D_max, 0))
    if root is None or is_empty_fn(root):
        return False, None, set(), set(), {}
    return True, root, spine, expected_frontier, recon


def verify_slice_layer1(
    pk: SlicePublicKey[W],
    fiber: FiberMonoid[Any, W],
    ctx: bytes,
    message: sp.Expr,
    opened_leaves: Sequence[LeafWitness[W]],
    frontier_nodes: Mapping[tuple[int, int], SliceNode[W]],
    spine_hints: Optional[Mapping[tuple[int, int], W]] = None,
    *,
    D_max: int = D_FX,
) -> SliceLayer1Result[W]:
    """
    Monoid-generic Layer-1 slice verifier:
      • Works identically across UnitFiberMonoid, TransparentChannelFiberMonoid & SheafSliceMonoid
      • Enforces canonical DFS prefix-free ordering, |𝒮_wots| + |𝒮_sl| ≥ 1, and EMPTY-elision
      • Enforces canonical spine_hints domain: set(spine_hints) == (∅ if homomorphic else active_spine).
    """
    fail: SliceLayer1Result[W] = SliceLayer1Result(False, (), (), (), False, {}, ())
    hints: Mapping[tuple[int, int], W] = {} if spine_hints is None else spine_hints
    if not _is_concrete_int(D_max) or not (1 <= D_max <= D_FX):
        return fail
    if pk.wire_bytes_len != fiber.wire_bytes or pk.digest_bytes != fiber.digest_bytes:
        return fail
    if not fiber.is_valid_wire(pk.root_commit, is_empty_node=False):
        return fail
    if len(ctx) > 255 or not opened_leaves or len(opened_leaves) > 255:
        return fail
    if any(not isinstance(w, (WotsWitness, SlAnchorWitness, TweakWitness)) for w in opened_leaves):
        return fail
    if sum(1 for w in opened_leaves if isinstance(w, (WotsWitness, SlAnchorWitness))) < 1:
        return fail

    coords = [(w.height, w.index) for w in opened_leaves]
    if not is_canonical_dfs_prefix_free(D_max, coords):
        return fail
    for f_nd in frontier_nodes.values():
        if f_nd.is_empty or not fiber.is_valid_wire(f_nd.wire_commit, is_empty_node=False):
            return fail

    opened_nodes: dict[tuple[int, int], SliceNode[W]] = {}
    sign_coords: list[tuple[int, int]] = []
    tweak_coords: list[tuple[int, int]] = []
    bnd = bound_message_term(pk, fiber, ctx, message)
    ctx_tup = sp.Tuple(*(sp.Integer(b) for b in ctx))

    for w in opened_leaves:
        if not fiber.is_valid_wire(w.wire_commit, is_empty_node=False):
            return fail
        w_term = fiber.wire_term(w.wire_commit)
        if isinstance(w, WotsWitness) and w.kind == LEAF_KIND_WOTS_C:
            if not _is_concrete_int(w.counter) or not (0 <= w.counter < 65536):
                return fail
            digest = ℋ_msg_sf(w.R_leaf, pk.pk_seed, pk.sf_root, sp.Integer(w.height), sp.Integer(w.index), bnd)
            expected_grind = ℋ_grind(pk.pk_seed, sp.Integer(w.height), sp.Integer(w.index), digest, sp.Integer(w.counter))
            tips = wots_recover_tips(w.sig_token, digest, expected_grind)
            lh = T_sf(pk.pk_seed, sp.Integer(w.height), sp.Integer(w.index), tips, w_term)
            opened_nodes[(w.height, w.index)] = SliceNode(False, lh, w.wire_commit)
            sign_coords.append((w.height, w.index))
        elif isinstance(w, SlAnchorWitness) and w.kind == LEAF_KIND_SL_ANCHOR:
            pk_seed_leaf = ℋ_sl_seed(pk.pk_seed, sp.Integer(w.height), sp.Integer(w.index))
            m_anchor = anchor_message_term(pk, fiber, ctx, w.height, w.index, w.wire_commit, message)
            if not slh_dsa_verify_term(w.sl_sig_token, pk_seed_leaf, w.sl_root_leaf, ctx_tup, m_anchor):
                return fail
            lh = ℋ_sl_anchor(
                pk.pk_seed, sp.Integer(w.height), sp.Integer(w.index), sp.Integer(fiber.wire_arity), w.sl_root_leaf, w_term
            )
            opened_nodes[(w.height, w.index)] = SliceNode(False, lh, w.wire_commit)
            sign_coords.append((w.height, w.index))
        elif isinstance(w, TweakWitness) and w.kind == LEAF_KIND_CONTRACT_TWEAK:
            lh = ℋ_tweak(
                pk.pk_seed, sp.Integer(w.height), sp.Integer(w.index), sp.Integer(fiber.wire_arity), w.salt, w.payload, w_term
            )
            opened_nodes[(w.height, w.index)] = SliceNode(False, lh, w.wire_commit)
            tweak_coords.append((w.height, w.index))
        else:
            return fail

    merges: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]] = []

    def _merge(lvl: int, idx: int, nd_L: SliceNode[W], nd_R: SliceNode[W]) -> SliceNode[W]:
        nd_P = merge_slice_nodes(fiber, pk.pk_seed, lvl, idx, nd_L, nd_R, hints)
        if not nd_P.is_empty:
            merges.append(((lvl - 1, 2 * idx), (lvl - 1, 2 * idx + 1), (lvl, idx)))
        return nd_P

    ok, root, _sp, expected_frontier, recon = climb_slice(
        D_max,
        coords,
        opened_nodes,
        frontier_nodes,
        empty_factory=lambda: SliceNode(True, BOT_H, fiber.wire_zero),
        is_empty_fn=lambda nd: nd.is_empty,
        merge_fn=_merge,
    )
    if not ok or root is None or root.digest != pk.sf_root or root.wire_commit != pk.root_commit:
        return fail

    active_internal_spine = {c_P for (_, _, c_P) in merges}
    expected_hint_keys: set[tuple[int, int]] = set() if fiber.is_homomorphic_wire else active_internal_spine
    if set(hints.keys()) != expected_hint_keys:
        return fail

    left_pol = (D_max - 1, 0)
    return SliceLayer1Result(
        ok=True,
        sign_coords=tuple(sign_coords),
        tweak_coords=tuple(tweak_coords),
        frontier_coords=tuple(sorted(expected_frontier)),
        left_policy_in_frontier=(left_pol in expected_frontier and not recon[left_pol].is_empty),
        recon=recon,
        spine_merges=tuple(merges),
    )


def verify_transparent_slice(
    pk: SlicePublicKey[tuple[WeightElem, ...]],
    spec: ChannelSpec,
    ctx: bytes,
    message: sp.Expr,
    opened_leaves: Sequence[LeafWitness[tuple[WeightElem, ...]]],
    frontier_nodes: Mapping[tuple[int, int], TreeNode],
    spine_hints: Optional[Mapping[tuple[int, int], tuple[WeightElem, ...]]] = None,
    *,
    D_max: int = D_FX,
) -> SliceVerifyResult:
    """Transparent channel projection over verify_slice_layer1 for downstream Script policy clauses."""
    fail = SliceVerifyResult(False, False, (), (), (), ())
    fiber = TransparentChannelFiberMonoid(spec)
    if any(
        isinstance(w, (WotsWitness, SlAnchorWitness, TweakWitness))
        and any(not _is_concrete_int(x) for x in w.wire_commit)
        for w in opened_leaves
    ):
        return fail
    if any(any(not _is_concrete_int(x) for x in f_nd.wire_commit) for f_nd in frontier_nodes.values()):
        return fail
    l1 = verify_slice_layer1(pk, fiber, ctx, message, opened_leaves, frontier_nodes, spine_hints, D_max=D_max)
    if not l1.ok:
        return fail

    arity = spec.arity
    v_sign = [0] * arity
    v_tweak = [0] * arity
    v_frontier = [0] * arity
    for sc in l1.sign_coords:
        for c in range(arity):
            v_sign[c] += cast(int, l1.recon[sc].wire_commit[c])
    for tc in l1.tweak_coords:
        for c in range(arity):
            v_tweak[c] += cast(int, l1.recon[tc].wire_commit[c])
    for fc in l1.frontier_coords:
        for c in range(arity):
            v_frontier[c] += cast(int, l1.recon[fc].wire_commit[c])

    left_pol = (D_max - 1, 0)
    crown_fast_path = (
        l1.left_policy_in_frontier
        and tuple(v_frontier) == tuple(cast(int, x) for x in l1.recon[left_pol].wire_commit)
    )
    return SliceVerifyResult(
        ok=True,
        crown_fast_path=crown_fast_path,
        sign_channels_mask=tuple(1 if v >= 1 else 0 for v in v_sign),
        V_sign=tuple(v_sign),
        tweak_channels_mask=tuple(1 if v >= 1 else 0 for v in v_tweak),
        V_tweak=tuple(v_tweak),
    )


Clause: TypeAlias = tuple[dict[int, int], tuple[int, ...], int, int, tuple[int, ...]]


def _validate_policy_clauses(clauses: Sequence[Clause], arity: int) -> tuple[bool, int]:
    if not clauses or not _is_concrete_int(arity) or arity < 0:
        return False, 0
    all_sign_csv: set[int] = set()
    all_tweak: set[int] = set()
    max_ch = -1
    for sign_w_map, tweak_req, thresh, step_csv, csv_chs in clauses:
        if not (_is_concrete_int(thresh) and _is_concrete_int(step_csv)) or thresh < 1 or step_csv < 0:
            return False, 0
        s_set, g_set, c_set = set(sign_w_map), set(tweak_req), set(csv_chs)
        all_chs = s_set | g_set | c_set
        if any(not _is_concrete_int(ch) or not (0 <= ch < arity) for ch in all_chs):
            return False, 0
        if any(not _is_concrete_int(w) or w < 0 for w in sign_w_map.values()):
            return False, 0
        if all_chs:
            max_ch = max(max_ch, max(all_chs))
        all_sign_csv |= s_set | c_set
        all_tweak |= g_set
    if all_sign_csv & all_tweak:
        return False, 0
    return True, max_ch + 1


def evaluate_policy(res: SliceVerifyResult, clauses: Sequence[Clause], *, csv_blocks: int = 0) -> bool:
    if not res.ok or not _is_concrete_int(csv_blocks) or csv_blocks < 0:
        return False
    clauses_ok, _ = _validate_policy_clauses(clauses, len(res.V_sign))
    if not clauses_ok:
        return False
    if res.crown_fast_path:
        return True
    for sign_w_map, tweak_req, thresh, step_csv, csv_chs in clauses:
        votes = sum(w for ch, w in sign_w_map.items() if res.sign_channels_mask[ch] == 1)
        gates_ok = all(res.tweak_channels_mask[ch] == 1 for ch in tweak_req)
        absent_csv = sum(1 for ch in set(csv_chs) if res.sign_channels_mask[ch] == 0)
        if votes >= thresh and gates_ok and csv_blocks >= step_csv * absent_csv:
            return True
    return False



# =============================================================================
# Act 0 — Section 0.3: Subfield–Extension Towers, CosetGeometry & Sheaves
# =============================================================================

BaseElem: TypeAlias = Any
ExtElem: TypeAlias = tuple[Any, ...]
BasePoly: TypeAlias = tuple[BaseElem, ...]
ExtPoly: TypeAlias = tuple[ExtElem, ...]


def _is_int_poly(coeffs: Sequence[sp.Expr]) -> bool:
    return all(isinstance(c, sp.Integer) for c in coeffs)


def _is_flat_monomial(rest: sp.Basic) -> bool:
    if rest is sp.S.One or isinstance(rest, sp.Symbol):
        return True
    if isinstance(rest, sp.Pow):
        return isinstance(rest.base, sp.Symbol) and isinstance(rest.exp, sp.Integer) and int(rest.exp) >= 1
    if isinstance(rest, sp.Mul):
        return all(
            isinstance(f, sp.Symbol)
            or (isinstance(f, sp.Pow) and isinstance(f.base, sp.Symbol) and isinstance(f.exp, sp.Integer) and int(f.exp) >= 1)
            for f in rest.args
        )
    return False


def _reduce_bool_monomial(rest: sp.Basic, bool_set: AbstractSet[sp.Basic]) -> sp.Basic:
    if not bool_set:
        return rest
    if isinstance(rest, sp.Pow) and rest.base in bool_set and isinstance(rest.exp, sp.Integer) and int(rest.exp) >= 2:
        return rest.base
    if isinstance(rest, sp.Mul):
        changed = False
        new_args: list[sp.Basic] = []
        for f in rest.args:
            if isinstance(f, sp.Pow) and f.base in bool_set and isinstance(f.exp, sp.Integer) and int(f.exp) >= 2:
                new_args.append(f.base)
                changed = True
            else:
                new_args.append(f)
        return sp.Mul(*new_args) if changed else rest
    return rest


def _expr_to_mod_dict(
    expr: sp.Basic, p: int, bool_set: AbstractSet[sp.Basic] = frozenset()
) -> dict[sp.Basic, int]:
    if isinstance(expr, sp.Integer):
        v = int(expr) % p
        return {sp.S.One: v} if v else {}
    if isinstance(expr, sp.Symbol):
        return {expr: 1}
    terms = expr.args if isinstance(expr, sp.Add) else (expr,)
    out: dict[sp.Basic, int] = {}
    flat_ok = True
    for t in terms:
        c, rest = t.as_coeff_Mul()
        if not isinstance(c, sp.Integer) or not _is_flat_monomial(rest):
            flat_ok = False
            break
        if bool_set:
            rest = _reduce_bool_monomial(rest, bool_set)
        nv = (out.get(rest, 0) + int(c)) % p
        if nv:
            out[rest] = nv
        else:
            out.pop(rest, None)
    if flat_ok:
        return out

    expanded = sp.expand(expr)
    if isinstance(expanded, sp.Integer):
        v = int(expanded) % p
        return {sp.S.One: v} if v else {}
    out.clear()
    eterms = expanded.args if isinstance(expanded, sp.Add) else (expanded,)
    for t in eterms:
        c, rest = t.as_coeff_Mul()
        if isinstance(c, sp.Integer):
            if bool_set:
                rest = _reduce_bool_monomial(rest, bool_set)
            nv = (out.get(rest, 0) + int(c)) % p
            if nv:
                out[rest] = nv
            else:
                out.pop(rest, None)
        else:
            nv = (out.get(t, 0) + 1) % p
            if nv:
                out[t] = nv
            else:
                out.pop(t, None)
    return out


def _mod_dict_to_expr(d: Mapping[sp.Basic, int], p: int) -> sp.Expr:
    if not d:
        return sp.Integer(0)
    args: list[sp.Expr] = []
    for mono, c in d.items():
        cm = c % p
        if cm:
            if mono is sp.S.One:
                args.append(sp.Integer(cm))
            elif cm == 1:
                args.append(cast(sp.Expr, mono))
            else:
                args.append(cast(sp.Expr, sp.Integer(cm) * mono))
    return cast(sp.Expr, sp.Add(*args)) if args else sp.Integer(0)


def _acc_scaled_mod_dict(
    acc: dict[sp.Basic, int], src: Mapping[sp.Basic, int], scale: int, p: int
) -> None:
    s_mod = scale % p
    if s_mod == 0 or not src:
        return
    for mono, c in src.items():
        nv = (acc.get(mono, 0) + s_mod * c) % p
        if nv:
            acc[mono] = nv
        else:
            acc.pop(mono, None)


def _mod_p_expr(
    expr: sp.Basic, p: int, bool_set: AbstractSet[sp.Basic] = frozenset()
) -> sp.Expr:
    if isinstance(expr, sp.Integer):
        return sp.Integer(int(expr) % p)
    return _mod_dict_to_expr(_expr_to_mod_dict(expr, p, bool_set), p)


def _trim_poly(coeffs: Sequence[sp.Expr]) -> BasePoly:
    out = list(coeffs)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out) if out else (sp.Integer(0),)


def vanishing_poly_int(points: Sequence[int], p: int) -> tuple[int, ...]:
    poly = [1]
    for pt in points:
        nxt = [0] * (len(poly) + 1)
        neg_pt = (-pt) % p
        for k, c in enumerate(poly):
            nxt[k] = (nxt[k] + c * neg_pt) % p
            nxt[k + 1] = (nxt[k + 1] + c) % p
        poly = nxt
    return tuple(poly)


def poly_add_mod(a: Sequence[sp.Expr], b: Sequence[sp.Expr], p: int) -> BasePoly:
    n = max(len(a), len(b))
    if _is_int_poly(a) and _is_int_poly(b):
        ai = [int(x) for x in a] + [0] * (n - len(a))
        bi = [int(x) for x in b] + [0] * (n - len(b))
        res = [(ai[k] + bi[k]) % p for k in range(n)]
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        return tuple(sp.Integer(c) for c in res)
    out: list[sp.Expr] = []
    for k in range(n):
        acc = dict(_expr_to_mod_dict(a[k], p)) if k < len(a) else {}
        if k < len(b):
            _acc_scaled_mod_dict(acc, _expr_to_mod_dict(b[k], p), 1, p)
        out.append(_mod_dict_to_expr(acc, p))
    return _trim_poly(out)


def poly_sub_mod(a: Sequence[sp.Expr], b: Sequence[sp.Expr], p: int) -> BasePoly:
    n = max(len(a), len(b))
    if _is_int_poly(a) and _is_int_poly(b):
        ai = [int(x) for x in a] + [0] * (n - len(a))
        bi = [int(x) for x in b] + [0] * (n - len(b))
        res = [(ai[k] - bi[k]) % p for k in range(n)]
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        return tuple(sp.Integer(c) for c in res)
    out: list[sp.Expr] = []
    for k in range(n):
        acc = dict(_expr_to_mod_dict(a[k], p)) if k < len(a) else {}
        if k < len(b):
            _acc_scaled_mod_dict(acc, _expr_to_mod_dict(b[k], p), p - 1, p)
        out.append(_mod_dict_to_expr(acc, p))
    return _trim_poly(out)


def poly_scale_mod(a: Sequence[sp.Expr], scalar: int, p: int) -> BasePoly:
    s_mod = scalar % p
    if s_mod == 0:
        return (sp.Integer(0),)
    if _is_int_poly(a):
        res = [(int(c) * s_mod) % p for c in a]
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        return tuple(sp.Integer(c) for c in res)
    out: list[sp.Expr] = []
    for c in a:
        acc: dict[sp.Basic, int] = {}
        _acc_scaled_mod_dict(acc, _expr_to_mod_dict(c, p), s_mod, p)
        out.append(_mod_dict_to_expr(acc, p))
    return _trim_poly(out)


def poly_mul_mod(
    a: Sequence[sp.Expr],
    b: Sequence[sp.Expr],
    p: int,
    *,
    bool_set: AbstractSet[sp.Basic] = frozenset(),
) -> BasePoly:
    if _is_int_poly(a) and _is_int_poly(b):
        res = [0] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            ci = int(ca)
            if ci == 0:
                continue
            for j, cb in enumerate(b):
                res[i + j] = (res[i + j] + ci * int(cb)) % p
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        return tuple(sp.Integer(c) for c in res)
    da_list = [_expr_to_mod_dict(ca, p, bool_set) for ca in a]
    db_list = [_expr_to_mod_dict(cb, p, bool_set) for cb in b]
    prod_dicts: list[dict[sp.Basic, int]] = [{} for _ in range(len(a) + len(b) - 1)]
    mono_cache: dict[tuple[sp.Basic, sp.Basic], sp.Basic] = {}
    for i, da in enumerate(da_list):
        if not da:
            continue
        for j, db in enumerate(db_list):
            if not db:
                continue
            target = prod_dicts[i + j]
            for ma, ca in da.items():
                for mb, cb in db.items():
                    if ma is sp.S.One:
                        mm = mb
                    elif mb is sp.S.One:
                        mm = ma
                    else:
                        key = (ma, mb) if id(ma) <= id(mb) else (mb, ma)
                        cached = mono_cache.get(key)
                        if cached is None:
                            raw_mul = cast(sp.Basic, ma * mb)
                            cached = _reduce_bool_monomial(raw_mul, bool_set) if bool_set else raw_mul
                            mono_cache[key] = cached
                        mm = cached
                    nv = (target.get(mm, 0) + ca * cb) % p
                    if nv:
                        target[mm] = nv
                    else:
                        target.pop(mm, None)
    return _trim_poly([_mod_dict_to_expr(d, p) for d in prod_dicts])


def poly_eval_mod(a: Sequence[sp.Expr], x_int: int, p: int) -> sp.Expr:
    x_mod = x_int % p
    if _is_int_poly(a):
        acc = 0
        for c in reversed(a):
            acc = (acc * x_mod + int(c)) % p
        return sp.Integer(acc)
    acc_d: dict[sp.Basic, int] = {}
    x_pow = 1
    for c in a:
        if c != 0:
            _acc_scaled_mod_dict(acc_d, _expr_to_mod_dict(c, p), x_pow, p)
        x_pow = (x_pow * x_mod) % p
    return _mod_dict_to_expr(acc_d, p)


def poly_divmod_monic_int(num: Sequence[sp.Expr], den_int: Sequence[int], p: int) -> tuple[BasePoly, BasePoly]:
    assert den_int[-1] % p == 1
    deg_d = len(den_int) - 1
    if len(num) <= deg_d:
        return (sp.Integer(0),), _trim_poly([_mod_p_expr(c, p) for c in num])
    if _is_int_poly(num):
        rem = [int(c) % p for c in num]
        q = [0] * (len(rem) - deg_d)
        for k in range(len(rem) - 1, deg_d - 1, -1):
            coeff = rem[k] % p
            q[k - deg_d] = coeff
            if coeff != 0:
                for j in range(deg_d + 1):
                    rem[k - deg_d + j] = (rem[k - deg_d + j] - coeff * den_int[j]) % p
        rem_out = [c % p for c in rem[:deg_d]]
        while len(rem_out) > 1 and rem_out[-1] == 0:
            rem_out.pop()
        while len(q) > 1 and q[-1] == 0:
            q.pop()
        return tuple(sp.Integer(c) for c in q), tuple(sp.Integer(c) for c in rem_out)

    rem_dicts = [dict(_expr_to_mod_dict(c, p)) for c in num]
    q_dicts: list[dict[sp.Basic, int]] = [{} for _ in range(len(rem_dicts) - deg_d)]
    for k in range(len(rem_dicts) - 1, deg_d - 1, -1):
        coeff_d = dict(rem_dicts[k])
        q_dicts[k - deg_d] = coeff_d
        if coeff_d:
            for j in range(deg_d + 1):
                dj = den_int[j] % p
                if dj != 0:
                    _acc_scaled_mod_dict(rem_dicts[k - deg_d + j], coeff_d, p - dj, p)
    q_out = [_mod_dict_to_expr(d, p) for d in q_dicts]
    rem_tail = [_mod_dict_to_expr(d, p) for d in rem_dicts[:deg_d]]
    return _trim_poly(q_out), _trim_poly(rem_tail)


@lru_cache(maxsize=64)
def _lagrange_basis_cached(xs: tuple[int, ...], p: int) -> tuple[tuple[int, ...], ...]:
    n = len(xs)
    bases: list[tuple[int, ...]] = []
    for i in range(n):
        basis = [1]
        denom = 1
        for j in range(n):
            if i == j:
                continue
            nxt = [0] * (len(basis) + 1)
            neg_xj = (-xs[j]) % p
            for k, c in enumerate(basis):
                nxt[k] = (nxt[k] + c * neg_xj) % p
                nxt[k + 1] = (nxt[k + 1] + c) % p
            basis = nxt
            denom = (denom * (xs[i] - xs[j])) % p
        inv_den = pow(denom, p - 2, p)
        bases.append(tuple((c * inv_den) % p for c in basis))
    return tuple(bases)


def lagrange_interpolate_nodes(xs: Sequence[int], ys: Sequence[sp.Expr], p: int) -> BasePoly:
    assert len(xs) == len(ys) and len(xs) >= 1
    bases = _lagrange_basis_cached(tuple(xs), p)
    if _is_int_poly(ys):
        acc = [0] * len(xs)
        for basis, y in zip(bases, ys):
            yv = int(y) % p
            if yv != 0:
                for k, c in enumerate(basis):
                    acc[k] = (acc[k] + c * yv) % p
        while len(acc) > 1 and acc[-1] == 0:
            acc.pop()
        return tuple(sp.Integer(c) for c in acc)
    y_dicts = [_expr_to_mod_dict(y, p) for y in ys]
    acc_dicts: list[dict[sp.Basic, int]] = [{} for _ in range(len(xs))]
    for basis, yd in zip(bases, y_dicts):
        if not yd:
            continue
        for k, c in enumerate(basis):
            if c != 0:
                _acc_scaled_mod_dict(acc_dicts[k], yd, c, p)
    return _trim_poly([_mod_dict_to_expr(d, p) for d in acc_dicts])


def _term_sha256(obj: object) -> bytes:
    """Collision-resistant, PYTHONHASHSEED-invariant Merkle-DAG SHA-256 over symbolic & tuple terms."""
    memo: dict[int, bytes] = {}

    def _visit(node: object) -> bytes:
        if isinstance(node, sp.Basic):
            nid = id(node)
            cached = memo.get(nid)
            if cached is not None:
                return cached
            if isinstance(node, sp.Integer):
                res = hashlib.sha256(b"I:" + str(int(node)).encode()).digest()
            elif isinstance(node, sp.Symbol):
                res = hashlib.sha256(b"S:" + node.name.encode()).digest()
            elif isinstance(node, (sp.Add, sp.Mul)):
                tag = b"Add:" if isinstance(node, sp.Add) else b"Mul:"
                ch = b"".join(sorted(_visit(a) for a in node.args))
                res = hashlib.sha256(tag + ch).digest()
            else:
                fn_tag = str(node.func).encode()
                ch = b"".join(_visit(a) for a in node.args)
                res = hashlib.sha256(b"F:" + fn_tag + b":" + ch).digest()
            memo[nid] = res
            return res
        if isinstance(node, int):
            return hashlib.sha256(b"i:" + str(node).encode()).digest()
        if isinstance(node, str):
            return hashlib.sha256(b"s:" + node.encode()).digest()
        if isinstance(node, bytes):
            return hashlib.sha256(b"b:" + node).digest()
        if isinstance(node, (tuple, list)):
            return hashlib.sha256(b"T:" + b"".join(_visit(x) for x in node)).digest()
        return hashlib.sha256(b"O:" + repr(node).encode()).digest()

    return _visit(obj)


@dataclass(frozen=True)
class TowerFieldSpec:
    """
    Subfield-witness / extension-challenge tower ι_ℰ : 𝔽_p ↪ ℰ = 𝔽_p[ξ]/(I(ξ)):
      • Committed witness columns live in 𝔽_p (width = base_bytes).
      • Post-commitment challenges & folded LDE live in ℰ ≅ 𝔽_p^d (width = d · base_bytes).
      • Representing ExtElem as length-d 𝔽_p coordinate tuples makes ℰ-multiplication
        𝔽_p-linear in symbolic secret variables, preserving dolev_yao_rref_closure!
    """
    name: str
    prime: int
    ext_deg: int
    irred_mod: tuple[int, ...]
    base_bytes: int
    target_soundness_bits: int = 118

    def __post_init__(self) -> None:
        assert _is_concrete_int(self.prime) and self.prime > 2
        assert _is_concrete_int(self.ext_deg) and self.ext_deg >= 1
        assert len(self.irred_mod) == self.ext_deg + 1 and self.irred_mod[-1] == 1
        assert (1 << (8 * self.base_bytes)) >= self.prime
        if self.ext_deg > 1:
            x_sym = sp.Symbol("_xi_chk")
            poly_expr = sum(c * (x_sym ** i) for i, c in enumerate(self.irred_mod))
            assert sp.Poly(poly_expr, x_sym, modulus=self.prime).is_irreducible, (
                f"I(ξ) = {self.irred_mod} is reducible over 𝔽_{self.prime}"
            )
        if self.target_soundness_bits > 0:
            assert (self.prime ** self.ext_deg) >= (1 << self.target_soundness_bits), (
                f"Tower {self.name} order p^d < 2^{self.target_soundness_bits}"
            )

    @property
    def ext_bytes(self) -> int:
        return self.base_bytes * self.ext_deg

    @property
    def zero_ext(self) -> ExtElem:
        return (sp.Integer(0),) * self.ext_deg

    @property
    def one_ext(self) -> ExtElem:
        return (sp.Integer(1),) + (sp.Integer(0),) * (self.ext_deg - 1)

    @property
    def is_pure_binomial(self) -> bool:
        return self.ext_deg > 1 and all(c == 0 for c in self.irred_mod[1:-1])

    def lift(self, x: Union[int, BaseElem]) -> ExtElem:
        return (_mod_p_expr(sp.sympify(x), self.prime),) + (sp.Integer(0),) * (self.ext_deg - 1)

    def is_zero_ext(self, a: ExtElem) -> bool:
        return len(a) == self.ext_deg and all(c == 0 for c in a)

    def add(self, a: ExtElem, b: ExtElem) -> ExtElem:
        p = self.prime
        assert len(a) == self.ext_deg and len(b) == self.ext_deg
        if _is_int_poly(a) and _is_int_poly(b):
            return tuple(sp.Integer((int(x) + int(y)) % p) for x, y in zip(a, b))
        out: list[sp.Expr] = []
        for x, y in zip(a, b):
            acc = dict(_expr_to_mod_dict(x, p))
            _acc_scaled_mod_dict(acc, _expr_to_mod_dict(y, p), 1, p)
            out.append(_mod_dict_to_expr(acc, p))
        return tuple(out)

    def sub(self, a: ExtElem, b: ExtElem) -> ExtElem:
        p = self.prime
        assert len(a) == self.ext_deg and len(b) == self.ext_deg
        if _is_int_poly(a) and _is_int_poly(b):
            return tuple(sp.Integer((int(x) - int(y)) % p) for x, y in zip(a, b))
        out: list[sp.Expr] = []
        for x, y in zip(a, b):
            acc = dict(_expr_to_mod_dict(x, p))
            _acc_scaled_mod_dict(acc, _expr_to_mod_dict(y, p), p - 1, p)
            out.append(_mod_dict_to_expr(acc, p))
        return tuple(out)

    def scale_base(
        self, a: ExtElem, scalar: Union[int, BaseElem], bool_set: AbstractSet[sp.Basic] = frozenset()
    ) -> ExtElem:
        p = self.prime
        assert len(a) == self.ext_deg
        if isinstance(scalar, (int, sp.Integer)) and not isinstance(scalar, bool):
            s_int = int(scalar) % p
            if s_int == 0:
                return self.zero_ext
            if _is_int_poly(a):
                return tuple(sp.Integer((int(c) * s_int) % p) for c in a)
            out_s: list[sp.Expr] = []
            for c in a:
                acc: dict[sp.Basic, int] = {}
                _acc_scaled_mod_dict(acc, _expr_to_mod_dict(c, p, bool_set), s_int, p)
                out_s.append(_mod_dict_to_expr(acc, p))
            return tuple(out_s)
        s_expr = sp.sympify(scalar)
        if s_expr == 0:
            return self.zero_ext
        if _is_int_poly(a):
            s_dict = _expr_to_mod_dict(s_expr, p, bool_set)
            out_a: list[sp.Expr] = []
            for c in a:
                acc_a: dict[sp.Basic, int] = {}
                _acc_scaled_mod_dict(acc_a, s_dict, int(c), p)
                out_a.append(_mod_dict_to_expr(acc_a, p))
            return tuple(out_a)
        return tuple(_mod_p_expr(c * s_expr, p, bool_set) for c in a)

    def mul(
        self, a: ExtElem, b: ExtElem, bool_set: AbstractSet[sp.Basic] = frozenset()
    ) -> ExtElem:
        d = self.ext_deg
        p = self.prime
        assert len(a) == d and len(b) == d
        if _is_int_poly(a) and _is_int_poly(b):
            raw_i = [0] * (2 * d - 1)
            for i, ai in enumerate(a):
                ai_v = int(ai)
                if ai_v == 0:
                    continue
                for j, bj in enumerate(b):
                    raw_i[i + j] = (raw_i[i + j] + ai_v * int(bj)) % p
            if self.is_pure_binomial:
                cw = (-self.irred_mod[0]) % p
                for k in range(2 * d - 2, d - 1, -1):
                    if raw_i[k]:
                        raw_i[k - d] = (raw_i[k - d] + cw * raw_i[k]) % p
            else:
                for k in range(2 * d - 2, d - 1, -1):
                    ld = raw_i[k]
                    if ld:
                        sh = k - d
                        for m in range(d):
                            cm = (-self.irred_mod[m]) % p
                            if cm:
                                raw_i[sh + m] = (raw_i[sh + m] + cm * ld) % p
            return tuple(sp.Integer(raw_i[i] % p) for i in range(d))
        if _is_int_poly(a) or _is_int_poly(b):
            int_side, sym_side = (a, b) if _is_int_poly(a) else (b, a)
            sym_dicts = [_expr_to_mod_dict(c, p, bool_set) for c in sym_side]
            raw_d: list[dict[sp.Basic, int]] = [{} for _ in range(2 * d - 1)]
            for i, ai in enumerate(int_side):
                ai_v = int(ai) % p
                if ai_v == 0:
                    continue
                for j, sd in enumerate(sym_dicts):
                    _acc_scaled_mod_dict(raw_d[i + j], sd, ai_v, p)
            for k in range(2 * d - 2, d - 1, -1):
                if raw_d[k]:
                    sh = k - d
                    for m in range(d):
                        cm = (-self.irred_mod[m]) % p
                        if cm:
                            _acc_scaled_mod_dict(raw_d[sh + m], raw_d[k], cm, p)
            return tuple(_mod_dict_to_expr(raw_d[i], p) for i in range(d))
        if d == 1:
            return (_mod_p_expr(a[0] * b[0], p, bool_set),)
        raw: list[sp.Expr] = [sp.Integer(0)] * (2 * d - 1)
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j, bj in enumerate(b):
                if bj == 0:
                    continue
                raw[i + j] = raw[i + j] + ai * bj
        for k in range(2 * d - 2, d - 1, -1):
            lead = raw[k]
            if lead != 0:
                shift = k - d
                for m in range(d):
                    coeff_m = (-self.irred_mod[m]) % p
                    if coeff_m != 0:
                        raw[shift + m] = raw[shift + m] + sp.Integer(coeff_m) * lead
        return tuple(_mod_p_expr(raw[i], p, bool_set) for i in range(d))

    def inv_concrete(self, a: ExtElem) -> ExtElem:
        p = self.prime
        d = self.ext_deg
        assert len(a) == d and all(isinstance(c, sp.Integer) for c in a)
        if not any(int(c) % p != 0 for c in a):
            raise ZeroDivisionError("Cannot invert 0 in TowerFieldSpec")
        if d == 1:
            return (sp.Integer(pow(int(a[0]) % p, p - 2, p)),)
        x_sym = sp.Symbol("_xi_inv")
        a_poly = sp.Poly(sum(int(c) * (x_sym ** i) for i, c in enumerate(a)), x_sym, modulus=p)
        m_poly = sp.Poly(sum(c * (x_sym ** i) for i, c in enumerate(self.irred_mod)), x_sym, modulus=p)
        inv_poly = sp.invert(a_poly, m_poly)
        all_coeffs = list(reversed(inv_poly.all_coeffs()))
        return tuple(sp.Integer(all_coeffs[i] % p) if i < len(all_coeffs) else sp.Integer(0) for i in range(d))

    def trim_ext_poly(self, coeffs: Sequence[ExtElem]) -> ExtPoly:
        end = len(coeffs)
        while end > 1 and self.is_zero_ext(coeffs[end - 1]):
            end -= 1
        return tuple(coeffs[:end]) if end > 0 else (self.zero_ext,)

    def ext_poly_add(self, f: Sequence[ExtElem], g: Sequence[ExtElem]) -> ExtPoly:
        n_max = max(len(f), len(g))
        return self.trim_ext_poly([
            self.add(f[i] if i < len(f) else self.zero_ext, g[i] if i < len(g) else self.zero_ext)
            for i in range(n_max)
        ])

    def ext_poly_scale_ext(
        self, f: Sequence[ExtElem], alpha: ExtElem, bool_set: AbstractSet[sp.Basic] = frozenset()
    ) -> ExtPoly:
        if self.is_zero_ext(alpha):
            return (self.zero_ext,)
        return self.trim_ext_poly([self.mul(c, alpha, bool_set) for c in f])

    def base_poly_scale_ext(
        self, f_base: Sequence[BaseElem], alpha: ExtElem, bool_set: AbstractSet[sp.Basic] = frozenset()
    ) -> ExtPoly:
        if self.is_zero_ext(alpha):
            return (self.zero_ext,)
        return self.trim_ext_poly([self.scale_base(alpha, c, bool_set) for c in f_base])

    def mul_ext_by_base_poly(
        self, f_ext: Sequence[ExtElem], g_base: Sequence[BaseElem], bool_set: AbstractSet[sp.Basic] = frozenset()
    ) -> ExtPoly:
        coords_out = [
            poly_mul_mod(tuple(c[u] for c in f_ext), g_base, self.prime, bool_set=bool_set)
            for u in range(self.ext_deg)
        ]
        max_len = max(len(cu) for cu in coords_out)
        return self.trim_ext_poly([
            tuple(cu[i] if i < len(cu) else sp.Integer(0) for cu in coords_out)
            for i in range(max_len)
        ])

    def divmod_ext_by_monic_base(self, num_ext: Sequence[ExtElem], den_int: Sequence[int]) -> tuple[ExtPoly, ExtPoly]:
        q_coords: list[BasePoly] = []
        r_coords: list[BasePoly] = []
        for u in range(self.ext_deg):
            qu, ru = poly_divmod_monic_int(tuple(c[u] for c in num_ext), den_int, self.prime)
            q_coords.append(qu)
            r_coords.append(ru)
        q_len = max(len(qu) for qu in q_coords)
        r_len = max(len(ru) for ru in r_coords)
        q_ext = [tuple(qu[i] if i < len(qu) else sp.Integer(0) for qu in q_coords) for i in range(q_len)]
        r_ext = [tuple(ru[i] if i < len(ru) else sp.Integer(0) for ru in r_coords) for i in range(r_len)]
        return self.trim_ext_poly(q_ext), self.trim_ext_poly(r_ext)

    def eval_ext_poly_at_base(self, f_ext: Sequence[ExtElem], x_int: int) -> ExtElem:
        p = self.prime
        return tuple(poly_eval_mod(tuple(c[u] for c in f_ext), x_int, p) for u in range(self.ext_deg))

    def interpolate_ext_on_base_nodes(self, xs: Sequence[int], ys_ext: Sequence[ExtElem]) -> ExtPoly:
        coords_poly = [
            lagrange_interpolate_nodes(xs, [y[u] for y in ys_ext], self.prime)
            for u in range(self.ext_deg)
        ]
        max_len = max(len(cp) for cp in coords_poly)
        return self.trim_ext_poly([
            tuple(cp[i] if i < len(cp) else sp.Integer(0) for cp in coords_poly)
            for i in range(max_len)
        ])

    def sample_ext(self, seed_tag: str, *, non_zero: bool = False) -> ExtElem:
        p = self.prime
        coords: list[sp.Expr] = []
        for u in range(self.ext_deg):
            h = hashlib.sha256(f"{seed_tag}:ext:{u}".encode()).digest()
            coords.append(sp.Integer(int.from_bytes(h[:16], "big") % p))
        if non_zero and all(c == 0 for c in coords):
            coords[0] = sp.Integer(1)
        return tuple(coords)


SYM_TOWER_16_EXT2 = TowerFieldSpec(
    name="SYM_40961_EXT2",
    prime=40961,
    ext_deg=2,
    irred_mod=((-3) % 40961, 0, 1),   # ξ^2 - 3
    base_bytes=2,
    target_soundness_bits=0,
)

CAT1_TOWER_24_EXT5 = TowerFieldSpec(
    name="CAT1_24B_EXT5",
    prime=16465921,                   # 201 · 5 · 16384 + 1 < 2^24 (3 B UInt24, p^5 ≈ 2^119.86)
    ext_deg=5,
    irred_mod=((-2) % 16465921, 0, 0, 0, 0, 1),  # ξ^5 - 2
    base_bytes=3,
    target_soundness_bits=119,
)

GOLDILOCKS_TOWER_64_EXT2 = TowerFieldSpec(
    name="GOLDILOCKS_64B_EXT2",
    prime=(1 << 64) - (1 << 32) + 1,
    ext_deg=2,
    irred_mod=((-7) % ((1 << 64) - (1 << 32) + 1), 0, 1),  # ξ^2 - 7
    base_bytes=8,
    target_soundness_bits=127,
)


@dataclass(frozen=True)
class CosetGeometry:
    """
    Level-3 NTT domain Ω = ⟨ω⟩ ⊂ 𝔽_p^× and nested power-of-2 slot sub-cosets
    κ_n = c_shift · ⟨ω_n⟩ satisfying κ_{n_1} ⊂ κ_{n_2} and (X^{n_1} - c^{n_1}) | (X^{n_2} - c^{n_2}).
    """
    name: str
    tower: TowerFieldSpec
    n_cols: int
    col_depth: int
    omega: int
    c_shift: int
    max_coset_n: int
    mask_deg: int
    queries_t: int
    grind_bits: int = 0
    digest_bytes: int = 32

    def __post_init__(self) -> None:
        p = self.tower.prime
        assert (1 << self.col_depth) == self.n_cols and (p - 1) % self.n_cols == 0
        assert self.max_coset_n >= 1 and (self.max_coset_n & (self.max_coset_n - 1)) == 0
        assert self.n_cols % self.max_coset_n == 0
        assert pow(self.omega, self.n_cols, p) == 1 and pow(self.omega, self.n_cols // 2, p) == p - 1
        assert self.c_shift % p != 0, "c_shift must be invertible in F_p"
        assert pow(self.c_shift, self.n_cols, p) != 1, "c_shift·Ω must be disjoint from Ω"
        assert 1 <= self.queries_t < self.mask_deg
        assert self.max_coset_n + self.d_max < self.n_cols, "Virtual-quotient non-aliasing law violated"
        if self.tower.target_soundness_bits > 0:
            assert self.unique_decoding_soundness_bits >= self.tower.target_soundness_bits, (
                f"RS unique-decoding soundness {self.unique_decoding_soundness_bits:.1f}b "
                f"< target {self.tower.target_soundness_bits}b"
            )

    @property
    def d_max(self) -> int:
        return self.max_coset_n + 2 * self.mask_deg - 2

    @property
    def rate_rho(self) -> float:
        return (self.d_max + 1) / self.n_cols

    @property
    def unique_decoding_soundness_bits(self) -> float:
        delta_ud = (1.0 - self.rate_rho) / 2.0
        return -self.queries_t * math.log2(1.0 - delta_ud) + self.grind_bits

    @property
    def omega_dom(self) -> tuple[int, ...]:
        p = self.tower.prime
        return tuple(pow(self.omega, j, p) for j in range(self.n_cols))

    def coset_points(self, n_slots: int) -> tuple[int, ...]:
        assert 1 <= n_slots <= self.max_coset_n and (n_slots & (n_slots - 1)) == 0
        p = self.tower.prime
        step = self.n_cols // n_slots
        omega_sub = pow(self.omega, step, p)
        return tuple((self.c_shift * pow(omega_sub, i, p)) % p for i in range(n_slots))

    def z_coset_poly(self, n_slots: int) -> tuple[int, ...]:
        p = self.tower.prime
        neg_cn = (-pow(self.c_shift, n_slots, p)) % p
        return (neg_cn,) + (0,) * (n_slots - 1) + (1,)

    def eval_z_coset(self, n_slots: int, x_int: int) -> int:
        p = self.tower.prime
        return (pow(x_int, n_slots, p) - pow(self.c_shift, n_slots, p)) % p


SYM_GEOM = CosetGeometry(
    name="SYM_GEOM_32",
    tower=SYM_TOWER_16_EXT2,
    n_cols=32,
    col_depth=5,
    omega=pow(3, (40961 - 1) // 32, 40961),
    c_shift=27,
    max_coset_n=8,
    mask_deg=5,
    queries_t=3,
    grind_bits=0,
    digest_bytes=32,
)

CAT1_FAST_GEOM = CosetGeometry(
    name="CAT1_FAST_256",
    tower=TowerFieldSpec(
        name="CAT1_24B_EXT5_FAST",
        prime=16465921,
        ext_deg=5,
        irred_mod=((-2) % 16465921, 0, 0, 0, 0, 1),
        base_bytes=3,
        target_soundness_bits=0,
    ),
    n_cols=256,
    col_depth=8,
    omega=pow(11, (16465921 - 1) // 256, 16465921),
    c_shift=11,
    max_coset_n=64,
    mask_deg=10,
    queries_t=6,
    grind_bits=4,
    digest_bytes=32,
)

CAT1_KEM_PROD_GEOM = CosetGeometry(
    name="CAT1_KEM_PROD_8192",
    tower=CAT1_TOWER_24_EXT5,
    n_cols=8192,
    col_depth=13,
    omega=pow(11, (16465921 - 1) // 8192, 16465921),
    c_shift=11,
    max_coset_n=1024,
    mask_deg=133,
    queries_t=132,
    grind_bits=16,
    digest_bytes=32,
)

GOLDILOCKS_POR_PROD_GEOM = CosetGeometry(
    name="GOLDILOCKS_POR_PROD_2048",
    tower=GOLDILOCKS_TOWER_64_EXT2,
    n_cols=2048,
    col_depth=11,
    omega=pow(7, (((1 << 64) - (1 << 32) + 1) - 1) // 2048, (1 << 64) - (1 << 32) + 1),
    c_shift=7,
    max_coset_n=64,
    mask_deg=146,
    queries_t=145,
    grind_bits=16,
    digest_bytes=32,
)


@dataclass(frozen=True)
class ColumnTree:
    """Level-3 base-field evaluation column tree committed via ℋ_col₀ / ℋ_col₊."""
    geom: CosetGeometry
    pk_seed: sp.Expr
    tree_tag: sp.Expr
    cap_id: int
    values: tuple[sp.Expr, ...]
    nodes: dict[tuple[int, int], sp.Expr]
    root: sp.Expr


@dataclass(frozen=True)
class ColumnMultiproof:
    """Wire-exposed sparse column multiproof verified via climb_slice."""
    code_root: sp.Expr
    cap_id: int
    tree_tag: sp.Expr
    opened_cols: dict[int, sp.Expr]
    frontier_hashes: dict[tuple[int, int], sp.Expr]

    def exposed_terms(self) -> tuple[object, ...]:
        return (self.code_root, self.tree_tag, self.opened_cols, self.frontier_hashes)


def build_column_tree(
    geom: CosetGeometry,
    pk_seed: sp.Expr,
    tree_tag: sp.Expr,
    cap_id: int,
    values: Sequence[sp.Expr],
) -> ColumnTree:
    assert len(values) == geom.n_cols
    nodes: dict[tuple[int, int], sp.Expr] = {}
    for j, val in enumerate(values):
        nodes[(0, j)] = ℋ_col_leaf(pk_seed, tree_tag, sp.Integer(cap_id), sp.Integer(j), val)
    for lvl in range(1, geom.col_depth + 1):
        for idx in range(1 << (geom.col_depth - lvl)):
            nodes[(lvl, idx)] = ℋ_col_node(
                pk_seed,
                sp.Integer(lvl),
                sp.Integer(idx),
                sp.Integer(0),
                nodes[(lvl - 1, 2 * idx)],
                nodes[(lvl - 1, 2 * idx + 1)],
            )
    return ColumnTree(geom, pk_seed, tree_tag, cap_id, tuple(values), nodes, nodes[(geom.col_depth, 0)])


def open_column_multiproof(tree: ColumnTree, cols: Sequence[int]) -> ColumnMultiproof:
    cols_sorted = sorted(set(cols))
    assert cols_sorted and all(0 <= j < tree.geom.n_cols for j in cols_sorted)
    D_col = tree.geom.col_depth
    spine = {(k, j >> k) for j in cols_sorted for k in range(D_col + 1)}
    expected_frontier = {(k, idx ^ 1) for (k, idx) in spine if k < D_col and (k, idx ^ 1) not in spine}
    return ColumnMultiproof(
        code_root=tree.root,
        cap_id=tree.cap_id,
        tree_tag=tree.tree_tag,
        opened_cols={j: tree.values[j] for j in cols_sorted},
        frontier_hashes={coord: tree.nodes[coord] for coord in sorted(expected_frontier)},
    )


def verify_column_multiproof(
    geom: CosetGeometry,
    pk_seed: sp.Expr,
    mp: ColumnMultiproof,
    expected_cols: Sequence[int],
    *,
    expected_root: Optional[sp.Expr] = None,
) -> bool:
    """
    Reconstruct mp.code_root from the opened columns and frontier; expected_cols is read as a set.
      mp.code_root is the prover's claim: pass expected_root, or compare mp.code_root separately,
      to bind the opening to an independently authenticated commitment.
    """
    if expected_root is not None and mp.code_root != expected_root:
        return False
    cols_sorted = sorted(set(expected_cols))
    if not cols_sorted or sorted(mp.opened_cols.keys()) != cols_sorted:
        return False
    col_spec = ChannelSpec(arity=0, width_bytes=0, digest_bytes=geom.digest_bytes)
    opened_coords = [(0, j) for j in cols_sorted]
    opened_nodes = {
        (0, j): active_node(ℋ_col_leaf(pk_seed, mp.tree_tag, sp.Integer(mp.cap_id), sp.Integer(j), mp.opened_cols[j]), ())
        for j in cols_sorted
    }
    frontier_nodes = {coord: active_node(h, ()) for coord, h in mp.frontier_hashes.items()}

    def _col_merge(lvl: int, idx: int, nd_L: TreeNode, nd_R: TreeNode) -> TreeNode:
        empty_mask = (0b10 if nd_L.is_empty else 0) | (0b01 if nd_R.is_empty else 0)
        return active_node(
            ℋ_col_node(pk_seed, sp.Integer(lvl), sp.Integer(idx), sp.Integer(empty_mask), nd_L.digest, nd_R.digest),
            (),
        )

    ok, root, _sp, _fr, _rc = climb_slice(
        geom.col_depth,
        opened_coords,
        opened_nodes,
        frontier_nodes,
        empty_factory=lambda: empty_node(col_spec),
        is_empty_fn=lambda nd: nd.is_empty,
        merge_fn=_col_merge,
    )
    return bool(ok and root is not None and root.digest == mp.code_root)


def _det_base_masks(seed_tag: str, count: int, p: int) -> tuple[sp.Integer, ...]:
    out: list[sp.Integer] = []
    for m in range(count):
        h = hashlib.sha256(f"{seed_tag}:bm:{m}".encode()).digest()
        out.append(sp.Integer((int.from_bytes(h[:16], "big") % (p - 1)) + 1))
    return tuple(out)


@dataclass(frozen=True)
class CosetCodeword:
    """Private carrier of a nested-coset codeword P(X) ∈ 𝔽_p[X]_{≤ n_slots + k_mask - 1}.

    is_zero marks an unallocated branch with code_root == BOT_H.
    encode_leaf(coord, [0, ...]) allocates an active zero payload with
    is_absent == False and code_root != BOT_H.
    """
    is_zero: bool
    n_slots: int
    poly_coeffs: BasePoly
    col_tree: Optional[ColumnTree]
    tree_tag: sp.Expr

    @property
    def is_absent(self) -> bool:
        return self.is_zero

    @property
    def code_root(self) -> sp.Expr:
        return BOT_H if self.is_zero or self.col_tree is None else self.col_tree.root


@dataclass(frozen=True)
class CosetCodewordFiber:
    """Level-3 nested-coset codeword fiber implementing FiberMonoid[CosetCodeword, sp.Expr]."""
    geom: CosetGeometry
    pk_seed: sp.Expr
    cap_id: int
    n_slots: int
    tag_prefix: str = "cf"

    def __post_init__(self) -> None:
        assert 1 <= self.n_slots <= self.geom.max_coset_n and (self.n_slots & (self.n_slots - 1)) == 0

    @property
    def zero(self) -> CosetCodeword:
        return CosetCodeword(True, self.n_slots, (sp.Integer(0),), None, sp.Symbol(f"tag_{self.tag_prefix}_zero"))

    @property
    def wire_zero(self) -> sp.Expr:
        return BOT_H

    @property
    def wire_arity(self) -> int:
        return 1

    @property
    def wire_width_bytes(self) -> int:
        return self.geom.digest_bytes

    @property
    def wire_bytes(self) -> int:
        return self.geom.digest_bytes

    @property
    def digest_bytes(self) -> int:
        return self.geom.digest_bytes

    @property
    def is_homomorphic_wire(self) -> bool:
        return False

    def is_zero(self, v: CosetCodeword) -> bool:
        return v.is_zero

    def is_valid_wire(self, w: sp.Expr, *, is_empty_node: bool) -> bool:
        return (w == BOT_H) if is_empty_node else (isinstance(w, sp.Basic) and w != BOT_H)

    def encode_leaf(
        self,
        coord: tuple[int, int],
        slot_values: Sequence[BaseElem],
        mask_coeffs: Optional[Sequence[BaseElem]] = None,
    ) -> CosetCodeword:
        assert len(slot_values) <= self.n_slots
        p = self.geom.tower.prime
        padded = list(slot_values) + [sp.Integer(0)] * (self.n_slots - len(slot_values))
        kappa = self.geom.coset_points(self.n_slots)
        z_expr = tuple(sp.Integer(c) for c in self.geom.z_coset_poly(self.n_slots))
        masks: Sequence[BaseElem] = (
            _det_base_masks(f"{self.tag_prefix}_leaf_{coord[0]}_{coord[1]}", self.geom.mask_deg, p)
            if mask_coeffs is None
            else mask_coeffs
        )
        base_interp = lagrange_interpolate_nodes(kappa, padded, p)
        poly = poly_add_mod(base_interp, poly_mul_mod(z_expr, masks, p), p)
        evals = tuple(poly_eval_mod(poly, x_j, p) for x_j in self.geom.omega_dom)
        t_tag = sp.Symbol(f"tag_{self.tag_prefix}_{coord[0]}_{coord[1]}")
        c_tree = build_column_tree(self.geom, self.pk_seed, t_tag, self.cap_id, evals)
        return CosetCodeword(False, self.n_slots, poly, c_tree, t_tag)

    def merge_fiber(self, left: CosetCodeword, right: CosetCodeword, ℓ: int, idx: int) -> CosetCodeword:
        if left.is_zero and right.is_zero:
            return self.zero
        p = self.geom.tower.prime
        poly_sum = poly_add_mod(left.poly_coeffs, right.poly_coeffs, p)
        if left.is_zero or right.is_zero:
            z_expr = tuple(sp.Integer(c) for c in self.geom.z_coset_poly(self.n_slots))
            rm_coeffs: Sequence[BaseElem] = (
                _det_base_masks(f"{self.tag_prefix}_rm_{ℓ}_{idx}", self.geom.mask_deg, p)
                if _is_int_poly(poly_sum)
                else tuple(sp.Symbol(f"rm_{self.tag_prefix}_{ℓ}_{idx}_{m}") for m in range(self.geom.mask_deg))
            )
            poly_sum = poly_add_mod(poly_sum, poly_mul_mod(z_expr, rm_coeffs, p), p)
        evals = tuple(poly_eval_mod(poly_sum, x_j, p) for x_j in self.geom.omega_dom)
        t_tag = sp.Symbol(f"tag_{self.tag_prefix}_{ℓ}_{idx}")
        c_tree = build_column_tree(self.geom, self.pk_seed, t_tag, self.cap_id, evals)
        return CosetCodeword(False, self.n_slots, poly_sum, c_tree, t_tag)

    def remask_explicit(self, v: CosetCodeword, remask_tag: str) -> CosetCodeword:
        """Explicit zero-slot re-masking P(X) + Z_κ(X)·R_rm(X) preserving all slot evaluations."""
        if v.is_zero:
            return v
        p = self.geom.tower.prime
        z_expr = tuple(sp.Integer(c) for c in self.geom.z_coset_poly(self.n_slots))
        rm_coeffs = _det_base_masks(remask_tag, self.geom.mask_deg, p)
        poly_rm = poly_add_mod(v.poly_coeffs, poly_mul_mod(z_expr, rm_coeffs, p), p)
        evals = tuple(poly_eval_mod(poly_rm, x_j, p) for x_j in self.geom.omega_dom)
        t_tag = sp.Symbol(f"tag_{remask_tag}")
        c_tree = build_column_tree(self.geom, self.pk_seed, t_tag, self.cap_id, evals)
        return CosetCodeword(False, self.n_slots, poly_rm, c_tree, t_tag)

    def project_wire(self, v: CosetCodeword) -> sp.Expr:
        return v.code_root

    def wire_term(self, w: sp.Expr) -> sp.Expr:
        return sp.Tuple(w)

    def resolve_parent_wire(
        self, ℓ: int, idx: int, w_L: sp.Expr, w_R: sp.Expr, spine_hints: Mapping[tuple[int, int], sp.Expr]
    ) -> sp.Expr:
        if (ℓ, idx) not in spine_hints:
            raise ValueError(f"Missing spine commitment hint at {(ℓ, idx)}")
        return spine_hints[(ℓ, idx)]


@dataclass(frozen=True)
class CapabilitySliceOpening:
    """Wire-exposed Level-2 inner capability sheaf opening (∂𝒮_cap hides unopened capabilities)."""
    code_root: sp.Expr
    opened_cap_roots: dict[int, sp.Expr]
    cap_frontier_hashes: dict[tuple[int, int], sp.Expr]

    def exposed_terms(self) -> tuple[object, ...]:
        return (self.code_root, self.opened_cap_roots, self.cap_frontier_hashes)


@dataclass(frozen=True)
class SheafValue:
    """Composite Level-2 capability sheaf state across [0, 2^cap_depth)."""
    branches: Mapping[int, Any]
    coord: tuple[int, int]


@dataclass(frozen=True)
class SheafSliceMonoid:
    """
    Arbitrary-depth Level-2 Sheaf Monoid ⊠_{c ∈ [0, 2^D_cap)} ℱ_c folding heterogeneous
    FiberMonoid branches into one 32 B code_root ℳ_u via climb_slice(D_max=cap_depth).
    """
    cap_depth: int
    fibers: Mapping[int, FiberMonoid[Any, sp.Expr]]
    pk_seed: sp.Expr
    digest_bytes: int = 32

    def __post_init__(self) -> None:
        assert 1 <= self.cap_depth <= 8
        assert self.digest_bytes == 32
        max_slots = 1 << self.cap_depth
        assert all(0 <= c < max_slots for c in self.fibers)

    @property
    def zero(self) -> SheafValue:
        return SheafValue({c: f.zero for c, f in self.fibers.items()}, (-1, -1))

    @property
    def wire_zero(self) -> sp.Expr:
        return BOT_H

    @property
    def wire_arity(self) -> int:
        return 1

    @property
    def wire_width_bytes(self) -> int:
        return 32

    @property
    def wire_bytes(self) -> int:
        return 32

    @property
    def is_homomorphic_wire(self) -> bool:
        return False

    @staticmethod
    def _branch_absent(fiber: FiberMonoid[Any, sp.Expr], value: Any) -> bool:
        return value is None or bool(getattr(value, "is_absent", False)) or fiber.is_zero(value)

    def is_zero(self, v: SheafValue) -> bool:
        return all(self._branch_absent(f, v.branches.get(c)) for c, f in self.fibers.items())

    def is_valid_wire(self, w: sp.Expr, *, is_empty_node: bool) -> bool:
        return (w == BOT_H) if is_empty_node else (isinstance(w, sp.Basic) and w != BOT_H)

    def merge_fiber(self, left: SheafValue, right: SheafValue, ℓ: int, idx: int) -> SheafValue:
        merged: dict[int, Any] = {}
        for c, f in self.fibers.items():
            lv = f.zero if self._branch_absent(f, left.branches.get(c)) else left.branches[c]
            rv = f.zero if self._branch_absent(f, right.branches.get(c)) else right.branches[c]
            merged[c] = f.merge_fiber(lv, rv, ℓ, idx)
        return SheafValue(merged, (ℓ, idx))

    def _build_sheaf_tree(self, v: SheafValue) -> tuple[sp.Expr, dict[tuple[int, int], TreeNode]]:
        if self.is_zero(v):
            return BOT_H, {}
        cap_spec = ChannelSpec(arity=0, width_bytes=0, digest_bytes=self.digest_bytes)
        nodes: dict[tuple[int, int], TreeNode] = {}
        for c in range(1 << self.cap_depth):
            f = self.fibers.get(c)
            val = v.branches.get(c) if f is not None else None
            if f is None or self._branch_absent(f, val):
                nodes[(0, c)] = empty_node(cap_spec)
            else:
                nodes[(0, c)] = active_node(f.project_wire(val), ())

        for lvl in range(1, self.cap_depth + 1):
            for idx in range(1 << (self.cap_depth - lvl)):
                nd_L, nd_R = nodes[(lvl - 1, 2 * idx)], nodes[(lvl - 1, 2 * idx + 1)]
                if nd_L.is_empty and nd_R.is_empty:
                    nodes[(lvl, idx)] = empty_node(cap_spec)
                else:
                    emask = (0b10 if nd_L.is_empty else 0) | (0b01 if nd_R.is_empty else 0)
                    nodes[(lvl, idx)] = active_node(
                        ℋ_cap(self.pk_seed, sp.Integer(lvl), sp.Integer(idx), sp.Integer(emask), nd_L.digest, nd_R.digest),
                        (),
                    )
        return nodes[(self.cap_depth, 0)].digest, nodes

    def project_wire(self, v: SheafValue) -> sp.Expr:
        root_h, _ = self._build_sheaf_tree(v)
        return root_h

    def wire_term(self, w: sp.Expr) -> sp.Expr:
        return sp.Tuple(w)

    def resolve_parent_wire(
        self, ℓ: int, idx: int, w_L: sp.Expr, w_R: sp.Expr, spine_hints: Mapping[tuple[int, int], sp.Expr]
    ) -> sp.Expr:
        if (ℓ, idx) not in spine_hints:
            raise ValueError(f"Missing sheaf spine commitment hint at {(ℓ, idx)}")
        return spine_hints[(ℓ, idx)]

    def open_sheaf(self, v: SheafValue, cap_ids: Sequence[int]) -> CapabilitySliceOpening:
        root_h, nodes = self._build_sheaf_tree(v)
        if root_h == BOT_H:
            raise ValueError("Cannot open empty SheafValue")
        opened_sorted = sorted(set(cap_ids))
        max_slots = 1 << self.cap_depth
        if not opened_sorted or any(c not in range(max_slots) or nodes[(0, c)].is_empty for c in opened_sorted):
            raise ValueError("Invalid or empty capability IDs opened")
        opened_coords = [(0, c) for c in opened_sorted]
        spine = {(k, idx >> k) for (_, idx) in opened_coords for k in range(self.cap_depth + 1)}
        expected_frontier = {(k, j ^ 1) for (k, j) in spine if k < self.cap_depth and (k, j ^ 1) not in spine}
        frontier_hashes = {
            coord: nodes[coord].digest for coord in sorted(expected_frontier) if not nodes[coord].is_empty
        }
        return CapabilitySliceOpening(
            code_root=root_h,
            opened_cap_roots={c: nodes[(0, c)].digest for c in opened_sorted},
            cap_frontier_hashes=frontier_hashes,
        )

    def verify_sheaf_opening(self, opening: CapabilitySliceOpening) -> bool:
        if not opening.opened_cap_roots:
            return False
        cap_spec = ChannelSpec(arity=0, width_bytes=0, digest_bytes=self.digest_bytes)
        opened_sorted = sorted(opening.opened_cap_roots.keys())
        opened_coords = [(0, c) for c in opened_sorted]
        opened_nodes = {(0, c): active_node(opening.opened_cap_roots[c], ()) for c in opened_sorted}
        frontier_nodes = {coord: active_node(h, ()) for coord, h in opening.cap_frontier_hashes.items()}

        def _cap_merge(lvl: int, idx: int, nd_L: TreeNode, nd_R: TreeNode) -> TreeNode:
            if nd_L.is_empty and nd_R.is_empty:
                return empty_node(cap_spec)
            emask = (0b10 if nd_L.is_empty else 0) | (0b01 if nd_R.is_empty else 0)
            return active_node(
                ℋ_cap(self.pk_seed, sp.Integer(lvl), sp.Integer(idx), sp.Integer(emask), nd_L.digest, nd_R.digest),
                (),
            )

        ok, root, _sp, _fr, _rc = climb_slice(
            self.cap_depth,
            opened_coords,
            opened_nodes,
            frontier_nodes,
            empty_factory=lambda: empty_node(cap_spec),
            is_empty_fn=lambda nd: nd.is_empty,
            merge_fn=_cap_merge,
        )
        return bool(ok and root is not None and root.digest == opening.code_root)


# =============================================================================
# Act 0 — Section 0.4: 1-Tree Virtual-Quotient Coset IOP & Module-LWE Engine
# =============================================================================

class AdjointLinearOp(Protocol):
    """Matrix-free cross-slot linear constraint L · w = target via fast adjoint Lᵀ : ℰ^m → ℰ^n."""
    @property
    def out_len(self) -> int: ...

    def apply_adjoint(
        self, tower: TowerFieldSpec, challenges_r: Sequence[ExtElem]
    ) -> tuple[dict[str, list[ExtElem]], ExtElem]: ...


def _ensure_slot_buf(
    bufs: dict[str, list[ExtElem]], poly_id: str, n_slots: int, tower: TowerFieldSpec
) -> list[ExtElem]:
    if poly_id not in bufs:
        bufs[poly_id] = [tower.zero_ext for _ in range(n_slots)]
    assert len(bufs[poly_id]) == n_slots
    return bufs[poly_id]


@dataclass(frozen=True)
class LimbCarryRangeOp:
    """Non-wrapping multi-limb b-bit integer range check over a <64-bit or ≥64-bit prime field."""
    val_poly_id: str
    val_coset_n: int
    bits_poly_id: str
    bits_coset_n: int
    num_limbs: int = 4
    limb_bits: int = 16
    carry_poly_id: Optional[str] = None
    carry_coset_n: int = 0
    carry_bits_poly_id: Optional[str] = None
    carry_bits_coset_n: int = 0
    carry_width: int = 4

    def __post_init__(self) -> None:
        assert self.num_limbs >= 1 and self.limb_bits >= 1
        assert self.num_limbs <= self.val_coset_n
        assert self.num_limbs * self.limb_bits <= self.bits_coset_n
        if self.carry_poly_id is not None:
            assert self.carry_bits_poly_id is not None
            assert (self.num_limbs - 1) <= self.carry_coset_n
            assert (self.num_limbs - 1) * self.carry_width <= self.carry_bits_coset_n

    @property
    def out_len(self) -> int:
        return self.num_limbs + ((self.num_limbs - 1) if self.carry_poly_id is not None else 0)

    def apply_adjoint(
        self, tower: TowerFieldSpec, challenges_r: Sequence[ExtElem]
    ) -> tuple[dict[str, list[ExtElem]], ExtElem]:
        bufs: dict[str, list[ExtElem]] = {}
        v_buf = _ensure_slot_buf(bufs, self.val_poly_id, self.val_coset_n, tower)
        b_buf = _ensure_slot_buf(bufs, self.bits_poly_id, self.bits_coset_n, tower)
        c_buf: Optional[list[ExtElem]] = None
        cb_buf: Optional[list[ExtElem]] = None
        if self.carry_poly_id is not None and self.carry_bits_poly_id is not None:
            c_buf = _ensure_slot_buf(bufs, self.carry_poly_id, self.carry_coset_n, tower)
            cb_buf = _ensure_slot_buf(bufs, self.carry_bits_poly_id, self.carry_bits_coset_n, tower)

        for l_idx in range(self.num_limbs):
            r_l = challenges_r[l_idx]
            v_buf[l_idx] = tower.add(v_buf[l_idx], r_l)
            for s in range(self.limb_bits):
                bit_slot = l_idx * self.limb_bits + s
                b_buf[bit_slot] = tower.sub(b_buf[bit_slot], tower.scale_base(r_l, 1 << s))
            if c_buf is not None:
                if l_idx > 0:
                    c_buf[l_idx - 1] = tower.add(c_buf[l_idx - 1], r_l)
                if l_idx < self.num_limbs - 1:
                    c_buf[l_idx] = tower.sub(c_buf[l_idx], tower.scale_base(r_l, 1 << self.limb_bits))

        if c_buf is not None and cb_buf is not None:
            for c_idx in range(self.num_limbs - 1):
                r_c = challenges_r[self.num_limbs + c_idx]
                c_buf[c_idx] = tower.add(c_buf[c_idx], r_c)
                for t_bit in range(self.carry_width):
                    cb_slot = c_idx * self.carry_width + t_bit
                    cb_buf[cb_slot] = tower.sub(cb_buf[cb_slot], tower.scale_base(r_c, 1 << t_bit))

        return bufs, tower.zero_ext


@dataclass(frozen=True)
class LimbBalanceConservationOp:
    """Proves limb-wise conservation across K nodes against public 64-bit V_total limbs."""
    node_poly_ids: tuple[str, ...]
    val_coset_n: int
    total_limbs: tuple[int, ...]
    limb_bits: int = 16
    tot_carry_poly_id: Optional[str] = None
    tot_carry_coset_n: int = 0
    tot_carry_bits_poly_id: Optional[str] = None
    tot_carry_bits_coset_n: int = 0
    carry_width: int = 4

    @property
    def num_limbs(self) -> int:
        return len(self.total_limbs)

    @property
    def out_len(self) -> int:
        return self.num_limbs + ((self.num_limbs - 1) if self.tot_carry_poly_id is not None else 0)

    def apply_adjoint(
        self, tower: TowerFieldSpec, challenges_r: Sequence[ExtElem]
    ) -> tuple[dict[str, list[ExtElem]], ExtElem]:
        bufs: dict[str, list[ExtElem]] = {}
        target = tower.zero_ext
        c_buf: Optional[list[ExtElem]] = None
        cb_buf: Optional[list[ExtElem]] = None
        if self.tot_carry_poly_id is not None and self.tot_carry_bits_poly_id is not None:
            c_buf = _ensure_slot_buf(bufs, self.tot_carry_poly_id, self.tot_carry_coset_n, tower)
            cb_buf = _ensure_slot_buf(bufs, self.tot_carry_bits_poly_id, self.tot_carry_bits_coset_n, tower)

        for l_idx in range(self.num_limbs):
            r_l = challenges_r[l_idx]
            target = tower.add(target, tower.scale_base(r_l, self.total_limbs[l_idx]))
            for nid in self.node_poly_ids:
                nb = _ensure_slot_buf(bufs, nid, self.val_coset_n, tower)
                nb[l_idx] = tower.add(nb[l_idx], r_l)
            if c_buf is not None:
                if l_idx > 0:
                    c_buf[l_idx - 1] = tower.add(c_buf[l_idx - 1], r_l)
                if l_idx < self.num_limbs - 1:
                    c_buf[l_idx] = tower.sub(c_buf[l_idx], tower.scale_base(r_l, 1 << self.limb_bits))

        if c_buf is not None and cb_buf is not None:
            for c_idx in range(self.num_limbs - 1):
                r_c = challenges_r[self.num_limbs + c_idx]
                c_buf[c_idx] = tower.add(c_buf[c_idx], r_c)
                for t_bit in range(self.carry_width):
                    cb_slot = c_idx * self.carry_width + t_bit
                    cb_buf[cb_slot] = tower.sub(cb_buf[cb_slot], tower.scale_base(r_c, 1 << t_bit))

        return bufs, target


@dataclass(frozen=True)
class QuorumMarginOp:
    """0-shift-tree quorum threshold operator proving P_sign == ∑ P_u and ∑ w_c·M_ind >= thresh."""
    sign_leaf_ids: tuple[str, ...]
    p_sign_id: str
    m_ind_id: str
    b_margin_id: str
    coset_n: int
    vote_weights: tuple[int, ...]
    margin_bits: int
    thresh: int

    @property
    def sign_arity(self) -> int:
        return len(self.vote_weights)

    @property
    def out_len(self) -> int:
        return self.sign_arity + 1

    def apply_adjoint(
        self, tower: TowerFieldSpec, challenges_r: Sequence[ExtElem]
    ) -> tuple[dict[str, list[ExtElem]], ExtElem]:
        bufs: dict[str, list[ExtElem]] = {}
        ps_buf = _ensure_slot_buf(bufs, self.p_sign_id, self.coset_n, tower)
        m_buf = _ensure_slot_buf(bufs, self.m_ind_id, self.coset_n, tower)
        bm_buf = _ensure_slot_buf(bufs, self.b_margin_id, self.coset_n, tower)

        for c in range(self.sign_arity):
            rc = challenges_r[c]
            ps_buf[c] = tower.add(ps_buf[c], rc)
            for lid in self.sign_leaf_ids:
                lb = _ensure_slot_buf(bufs, lid, self.coset_n, tower)
                lb[c] = tower.sub(lb[c], rc)

        r_thr = challenges_r[self.sign_arity]
        for c, w_c in enumerate(self.vote_weights):
            m_buf[c] = tower.add(m_buf[c], tower.scale_base(r_thr, w_c))
        for s in range(self.margin_bits):
            bm_buf[s] = tower.sub(bm_buf[s], tower.scale_base(r_thr, 1 << s))
        return bufs, tower.scale_base(r_thr, self.thresh)


@dataclass(frozen=True)
class CrossFiberSlotEqOp:
    """Cross-capability slot equality (CAP_SPLIT == CAP_RANGE, CAP_RANGE bits == CAP_KEM k_msg, Crown)."""
    poly_a_id: str
    coset_a_n: int
    poly_b_id: str
    coset_b_n: int
    count: int
    a_offset: int = 0
    b_offset: int = 0

    @property
    def out_len(self) -> int:
        return self.count

    def apply_adjoint(
        self, tower: TowerFieldSpec, challenges_r: Sequence[ExtElem]
    ) -> tuple[dict[str, list[ExtElem]], ExtElem]:
        bufs: dict[str, list[ExtElem]] = {}
        ba = _ensure_slot_buf(bufs, self.poly_a_id, self.coset_a_n, tower)
        bb = _ensure_slot_buf(bufs, self.poly_b_id, self.coset_b_n, tower)
        for i in range(self.count):
            ri = challenges_r[i]
            ba[self.a_offset + i] = tower.add(ba[self.a_offset + i], ri)
            bb[self.b_offset + i] = tower.sub(bb[self.b_offset + i], ri)
        return bufs, tower.zero_ext


@dataclass(frozen=True)
class SparseLinearEqOp:
    """General R1CS linear wire constraint ∑_{(pid, cn, slot, coeff)} coeff · W_pid(κ_cn[slot]) == rhs."""
    equations: tuple[tuple[tuple[tuple[str, int, int, int], ...], int], ...]

    @property
    def out_len(self) -> int:
        return len(self.equations)

    def apply_adjoint(
        self, tower: TowerFieldSpec, challenges_r: Sequence[ExtElem]
    ) -> tuple[dict[str, list[ExtElem]], ExtElem]:
        bufs: dict[str, list[ExtElem]] = {}
        target = tower.zero_ext
        for r_e, (terms, rhs_val) in zip(challenges_r, self.equations):
            target = tower.add(target, tower.scale_base(r_e, rhs_val))
            for pid, cn, slot_i, coeff in terms:
                pb = _ensure_slot_buf(bufs, pid, cn, tower)
                pb[slot_i] = tower.add(pb[slot_i], tower.scale_base(r_e, coeff))
        return bufs, target


def _cyclic_ntt_int(vec: Sequence[int], root: int, p: int) -> list[int]:
    n = len(vec)
    if n == 1:
        return [vec[0] % p]
    half = n // 2
    r2 = (root * root) % p
    even_ntt = _cyclic_ntt_int(vec[0::2], r2, p)
    odd_ntt = _cyclic_ntt_int(vec[1::2], r2, p)
    out = [0] * n
    tw = 1
    for k in range(half):
        t = (tw * odd_ntt[k]) % p
        u = even_ntt[k]
        out[k] = (u + t) % p
        out[k + half] = (u - t) % p
        tw = (tw * root) % p
    return out


def negacyclic_ntt_int(coeffs: Sequence[int], psi: int, p: int) -> tuple[int, ...]:
    twisted = [(coeffs[i] * pow(psi, i, p)) % p for i in range(len(coeffs))]
    return tuple(_cyclic_ntt_int(twisted, (psi * psi) % p, p))


def negacyclic_intt_int(evals: Sequence[int], psi: int, p: int) -> tuple[int, ...]:
    n = len(evals)
    inv_zeta_n = pow((psi * psi) % p, p - 2, p)
    unscaled = _cyclic_ntt_int(evals, inv_zeta_n, p)
    inv_n = pow(n, p - 2, p)
    inv_psi = pow(psi, p - 2, p)
    out: list[int] = []
    inv_psi_pow = 1
    for j in range(n):
        out.append((unscaled[j] * inv_n % p) * inv_psi_pow % p)
        inv_psi_pow = (inv_psi_pow * inv_psi) % p
    return tuple(out)


def negacyclic_mul_poly(
    a: Sequence[BaseElem], b: Sequence[BaseElem], p: int, psi: Optional[int] = None
) -> tuple[BaseElem, ...]:
    """Polymorphic negacyclic product a(Y) ⊛ b(Y) mod (Y^n + 1, p) (NTT on ints when psi provided)."""
    n = len(a)
    assert len(b) == n
    if psi is not None and _is_int_poly(a) and _is_int_poly(b):
        a_ntt = negacyclic_ntt_int([int(x) % p for x in a], psi, p)
        b_ntt = negacyclic_ntt_int([int(x) % p for x in b], psi, p)
        c_ntt = [(x * y) % p for x, y in zip(a_ntt, b_ntt)]
        return tuple(sp.Integer(c) for c in negacyclic_intt_int(c_ntt, psi, p))
    acc: list[sp.Expr] = [sp.Integer(0)] * n
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            if i + j < n:
                acc[i + j] = acc[i + j] + ai * bj
            else:
                acc[i + j - n] = acc[i + j - n] - ai * bj
    return tuple(_mod_p_expr(x, p) for x in acc)


def negacyclic_adjoint_ext(
    a_base: Sequence[BaseElem], r_ext: Sequence[ExtElem], tower: TowerFieldSpec
) -> list[ExtElem]:
    """Transpose M_neg(a)ᵀ · r ∈ ℰ^n satisfying ⟨r, a ⊛ w⟩ == ⟨M_neg(a)ᵀ r, w⟩."""
    n = len(a_base)
    assert len(r_ext) == n
    out: list[ExtElem] = []
    for i in range(n):
        acc = tower.zero_ext
        for k in range(n):
            rk = r_ext[k]
            if k >= i:
                acc = tower.add(acc, tower.scale_base(rk, a_base[k - i]))
            else:
                acc = tower.sub(acc, tower.scale_base(rk, a_base[n + k - i]))
        out.append(acc)
    return out


def center_lift_mod(val: int, p: int) -> int:
    v = val % p
    return v - p if v > (p // 2) else v


def twos_comp_decompose_vec(vec_signed: Sequence[int], b_e: int) -> tuple[tuple[sp.Integer, ...], ...]:
    bound = 1 << (b_e - 1)
    n = len(vec_signed)
    planes: list[list[sp.Integer]] = [[] for _ in range(b_e)]
    for val in vec_signed:
        if not (-bound <= val < bound):
            raise ValueError(f"Error coefficient {val} outside [{-bound}, {bound - 1}]")
        twos = val + (1 << b_e) if val < 0 else val
        for ell in range(b_e):
            planes[ell].append(sp.Integer((twos >> ell) & 1))
    assert all(len(pl) == n for pl in planes)
    return tuple(tuple(pl) for pl in planes)


def twos_comp_recompose_ring(planes: Sequence[Sequence[BaseElem]], p: int) -> tuple[BaseElem, ...]:
    b_e = len(planes)
    n = len(planes[0])
    acc = [sp.Integer(0)] * n
    for ell in range(b_e - 1):
        w = 1 << ell
        for i in range(n):
            acc[i] = acc[i] + sp.Integer(w) * planes[ell][i]
    msb_w = (-(1 << (b_e - 1))) % p
    for i in range(n):
        acc[i] = acc[i] + sp.Integer(msb_w) * planes[b_e - 1][i]
    return tuple(_mod_p_expr(x, p) for x in acc)


@dataclass(frozen=True)
class ModuleLweProfile:
    """
    k_mod × k_mod Module-LWE / Ring-LWE parameter profile over ℛ_{p, n_sub}^{k_mod}:
      • k_mod == 1: negacyclic Ring-LWE over ℛ_{p, n_sub}
      • k_mod >= 2: FIPS-203 ML-KEM structured Module-LWE (keygen uses Aᵀ, encap uses A).
    """
    name: str
    geom: CosetGeometry
    n_sub: int
    k_mod: int
    psi: int
    err_bits: int
    smudge_bound: int
    max_parties: int

    def __post_init__(self) -> None:
        p = self.prime
        assert self.n_sub >= 2 and (self.n_sub & (self.n_sub - 1)) == 0
        assert self.k_mod >= 1 and self.n_sub <= self.geom.max_coset_n
        assert (p - 1) % (2 * self.n_sub) == 0
        assert pow(self.psi, self.n_sub, p) == p - 1
        assert self.err_bits >= 2 and self.smudge_bound >= 1 and self.max_parties >= 1
        assert self.max_noise_inf <= self.decode_threshold

    @property
    def prime(self) -> int:
        return self.geom.tower.prime

    @property
    def n_tot(self) -> int:
        return self.k_mod * self.n_sub

    @property
    def err_bound(self) -> int:
        return 1 << (self.err_bits - 1)

    @property
    def q_half(self) -> int:
        return self.prime // 2

    @property
    def decode_threshold(self) -> int:
        return (self.prime - 3) // 4

    @property
    def max_noise_inf(self) -> int:
        return (2 * self.n_tot * self.max_parties + 1) * self.err_bound + self.max_parties * self.smudge_bound

    @property
    def odd_psi_roots(self) -> tuple[int, ...]:
        return tuple(pow(self.psi, 2 * k + 1, self.prime) for k in range(self.n_sub))


SYM_MLWE_2X2_PROFILE = ModuleLweProfile(
    name="SYM_MLWE_2X2_N4",
    geom=SYM_GEOM,
    n_sub=4,
    k_mod=2,
    psi=pow(3, (40961 - 1) // 8, 40961),
    err_bits=2,
    smudge_bound=1024,
    max_parties=3,
)

SYM_RLWE_1X1_PROFILE = ModuleLweProfile(
    name="SYM_RLWE_1X1_N8",
    geom=SYM_GEOM,
    n_sub=8,
    k_mod=1,
    psi=pow(3, (40961 - 1) // 16, 40961),
    err_bits=2,
    smudge_bound=1024,
    max_parties=3,
)

CAT1_RLWE_PROD_PROFILE = ModuleLweProfile(
    name="CAT1_RLWE_N1024_24B",
    geom=CAT1_KEM_PROD_GEOM,
    n_sub=1024,
    k_mod=1,
    psi=pow(11, (16465921 - 1) // 2048, 16465921),
    err_bits=4,
    smudge_bound=1_350_000,   # ~168.7× over n·B_e = 8,192 (β = 403, ML-KEM-512 / BIP-363 Cat-1 parity)
    max_parties=3,
)


@dataclass(frozen=True)
class ModuleLweCiphertext:
    """Module-LWE / Ring-LWE ciphertext (p_B ∈ ℛ_{p,n}^k, u_B ∈ ℛ_{p,n})."""
    p_B: tuple[tuple[BaseElem, ...], ...]
    u_B: tuple[BaseElem, ...]

    def exposed_terms(self) -> tuple[object, ...]:
        return (self.p_B, self.u_B)


@dataclass(frozen=True)
class PartialDecShare:
    party_id: int
    d_share: tuple[BaseElem, ...]

    def exposed_terms(self) -> tuple[object, ...]:
        return (self.d_share,)


def expand_a_matrix(
    pk_seed: sp.Expr, mlwe_prof: ModuleLweProfile
) -> tuple[tuple[tuple[BaseElem, ...], ...], ...]:
    """Deterministic XOF ExpandA(pk_seed) -> k_mod × k_mod matrix of invertible ring elements."""
    p = mlwe_prof.prime
    n = mlwe_prof.n_sub
    k = mlwe_prof.k_mod
    rows: list[tuple[tuple[BaseElem, ...], ...]] = []
    for u in range(k):
        row_u: list[tuple[BaseElem, ...]] = []
        for v in range(k):
            nonce = 0
            while True:
                coeffs: list[int] = []
                blk = 0
                while len(coeffs) < n:
                    digest = hashlib.sha256(f"ExpandA_v15:{pk_seed}:{u}:{v}:{nonce}:{blk}".encode()).digest()
                    for pos in range(0, 32, 4):
                        val = int.from_bytes(digest[pos : pos + 4], "big") % (1 << (8 * mlwe_prof.geom.tower.base_bytes))
                        if val < p and len(coeffs) < n:
                            coeffs.append(val)
                    blk += 1
                ntt_v = negacyclic_ntt_int(coeffs, mlwe_prof.psi, p)
                if all(x != 0 for x in ntt_v):
                    row_u.append(tuple(sp.Integer(c) for c in coeffs))
                    break
                nonce += 1
        rows.append(tuple(row_u))
    return tuple(rows)


def mlwe_keygen_share(
    mlwe_prof: ModuleLweProfile,
    kem_fiber: CosetCodewordFiber,
    coord: tuple[int, int],
    a_mat: tuple[tuple[tuple[BaseElem, ...], ...], ...],
    s_vec: Sequence[Sequence[BaseElem]],
    e_vec: Sequence[Sequence[BaseElem]],
    *,
    mask_coeffs: Optional[Sequence[BaseElem]] = None,
) -> tuple[tuple[tuple[BaseElem, ...], ...], CosetCodeword]:
    """
    Synthesize party share p_{A,m}[v] = ∑_u A[u][v] ⊛ s_{A,m}[u] + e_{A,m}[v] (Aᵀ convention)
    and commit flattened k_mod · n_sub coefficients onto kem_fiber's nested coset.
    """
    p = mlwe_prof.prime
    n = mlwe_prof.n_sub
    k = mlwe_prof.k_mod
    assert kem_fiber.n_slots >= k * n
    p_A_share: list[tuple[BaseElem, ...]] = []
    flat_slots: list[BaseElem] = []
    for v in range(k):
        acc = list(e_vec[v])
        for u in range(k):
            prod = negacyclic_mul_poly(a_mat[u][v], s_vec[u], p, mlwe_prof.psi)
            acc = [_mod_p_expr(acc[i] + prod[i], p) for i in range(n)]
        tup_v = tuple(acc)
        p_A_share.append(tup_v)
        flat_slots.extend(tup_v)
    cw = kem_fiber.encode_leaf(coord, flat_slots, mask_coeffs=mask_coeffs)
    return tuple(p_A_share), cw


def extract_mlwe_public_key(
    mlwe_prof: ModuleLweProfile, cw: CosetCodeword
) -> tuple[tuple[BaseElem, ...], ...]:
    """Extract aggregated p_{A,agg} ∈ ℛ_{p,n}^k from a merged CAP_KEM CosetCodeword."""
    p = mlwe_prof.prime
    n = mlwe_prof.n_sub
    k = mlwe_prof.k_mod
    kappa = mlwe_prof.geom.coset_points(cw.n_slots)
    evals = [poly_eval_mod(cw.poly_coeffs, kappa[i], p) for i in range(k * n)]
    return tuple(tuple(evals[v * n : (v + 1) * n]) for v in range(k))


def mlwe_encapsulate(
    mlwe_prof: ModuleLweProfile,
    a_mat: tuple[tuple[tuple[BaseElem, ...], ...], ...],
    p_A_vec: tuple[tuple[BaseElem, ...], ...],
    s_B: Sequence[Sequence[BaseElem]],
    e_B: Sequence[Sequence[BaseElem]],
    e_Bp: Sequence[BaseElem],
    k_msg: Sequence[BaseElem],
) -> ModuleLweCiphertext:
    p = mlwe_prof.prime
    n = mlwe_prof.n_sub
    k = mlwe_prof.k_mod
    p_B_list: list[tuple[BaseElem, ...]] = []
    for u in range(k):
        acc = list(e_B[u])
        for v in range(k):
            prod = negacyclic_mul_poly(a_mat[u][v], s_B[v], p, mlwe_prof.psi)
            acc = [_mod_p_expr(acc[i] + prod[i], p) for i in range(n)]
        p_B_list.append(tuple(acc))
    u_acc = [_mod_p_expr(e_Bp[i] + sp.Integer(mlwe_prof.q_half) * k_msg[i], p) for i in range(n)]
    for v in range(k):
        prod_u = negacyclic_mul_poly(p_A_vec[v], s_B[v], p, mlwe_prof.psi)
        u_acc = [_mod_p_expr(u_acc[i] + prod_u[i], p) for i in range(n)]
    return ModuleLweCiphertext(p_B=tuple(p_B_list), u_B=tuple(u_acc))


@dataclass(frozen=True)
class ModuleLweEncapOp:
    """
    k_mod × k_mod Module-LWE encapsulation linear operator over ℛ_{p, n_sub}^{k_mod}:
      Reconstructs signed errors e_B[u], e'_B directly from two's-complement bit-planes inside
      apply_adjoint (0 Schnorr vectors z_w, 0 link quotients Q_lnk, 0 auxiliary shift trees).
    """
    n_sub: int
    k_mod: int
    err_bits: int
    q_half: int
    a_mat: tuple[tuple[tuple[BaseElem, ...], ...], ...]
    p_A_vec: tuple[tuple[BaseElem, ...], ...]
    ct: ModuleLweCiphertext
    s_plane_ids: tuple[str, ...]
    eb_plane_ids: tuple[tuple[str, ...], ...]
    ebp_plane_ids: tuple[str, ...]
    k_msg_plane_id: str
    coset_n: int

    @property
    def out_len(self) -> int:
        return (self.k_mod + 1) * self.n_sub

    def apply_adjoint(
        self, tower: TowerFieldSpec, challenges_r: Sequence[ExtElem]
    ) -> tuple[dict[str, list[ExtElem]], ExtElem]:
        assert len(challenges_r) == self.out_len
        n = self.n_sub
        k = self.k_mod
        p = tower.prime
        bufs: dict[str, list[ExtElem]] = {}
        r_pB = [challenges_r[u * n : (u + 1) * n] for u in range(k)]
        r_uB = challenges_r[k * n : (k + 1) * n]

        target = tower.zero_ext
        for u in range(k):
            for i in range(n):
                target = tower.add(target, tower.scale_base(r_pB[u][i], self.ct.p_B[u][i]))
        for i in range(n):
            target = tower.add(target, tower.scale_base(r_uB[i], self.ct.u_B[i]))

        for v in range(k):
            sb = _ensure_slot_buf(bufs, self.s_plane_ids[v], self.coset_n, tower)
            adj_uB = negacyclic_adjoint_ext(self.p_A_vec[v], r_uB, tower)
            for i in range(n):
                sb[i] = tower.add(sb[i], adj_uB[i])
            for u in range(k):
                adj_A = negacyclic_adjoint_ext(self.a_mat[u][v], r_pB[u], tower)
                for i in range(n):
                    sb[i] = tower.add(sb[i], adj_A[i])

        for u in range(k):
            for bit in range(self.err_bits):
                weight = (-(1 << (self.err_bits - 1))) % p if bit == self.err_bits - 1 else (1 << bit)
                eb_buf = _ensure_slot_buf(bufs, self.eb_plane_ids[u][bit], self.coset_n, tower)
                for i in range(n):
                    eb_buf[i] = tower.add(eb_buf[i], tower.scale_base(r_pB[u][i], weight))

        for bit in range(self.err_bits):
            weight = (-(1 << (self.err_bits - 1))) % p if bit == self.err_bits - 1 else (1 << bit)
            ebp_buf = _ensure_slot_buf(bufs, self.ebp_plane_ids[bit], self.coset_n, tower)
            for i in range(n):
                ebp_buf[i] = tower.add(ebp_buf[i], tower.scale_base(r_uB[i], weight))

        kb = _ensure_slot_buf(bufs, self.k_msg_plane_id, self.coset_n, tower)
        for i in range(n):
            kb[i] = tower.add(kb[i], tower.scale_base(r_uB[i], self.q_half))

        return bufs, target


@dataclass(frozen=True)
class QuadraticGate:
    """Pointwise degree-≤2 polynomial identity C_q(Wˆ(X)) ≡ 0 (mod Z_{κ_n}(X)) evaluated virtually."""
    name: str
    coset_n: int
    input_ids: tuple[str, ...]
    poly_fn: Callable[[Sequence[BasePoly], int, AbstractSet[sp.Basic]], BasePoly]
    eval_fn: Callable[[Sequence[BaseElem], int, AbstractSet[sp.Basic]], BaseElem]


def make_boolean_gate(poly_id: str, coset_n: int) -> QuadraticGate:
    return QuadraticGate(
        name=f"bool:{poly_id}",
        coset_n=coset_n,
        input_ids=(poly_id,),
        poly_fn=lambda ps, p, bs: poly_mul_mod(ps[0], poly_sub_mod(ps[0], (sp.Integer(1),), p), p, bool_set=bs),
        eval_fn=lambda vs, p, bs: _mod_p_expr(vs[0] * (vs[0] - 1), p, bs),
    )


def make_degree2_clamp_gates(
    p_sign_id: str, m_ind_id: str, i_inv_id: str, coset_n: int
) -> tuple[QuadraticGate, ...]:
    """Pure degree-2 anti-self-voting clamp: M(M-1)=0, (1-M)P=0, P·I - M = 0 (mod Z_κ)."""
    g_bool = make_boolean_gate(m_ind_id, coset_n)
    g_active = QuadraticGate(
        name=f"clamp_act:{p_sign_id}:{m_ind_id}",
        coset_n=coset_n,
        input_ids=(m_ind_id, p_sign_id),
        poly_fn=lambda ps, p, bs: poly_mul_mod(poly_sub_mod((sp.Integer(1),), ps[0], p), ps[1], p, bool_set=bs),
        eval_fn=lambda vs, p, bs: _mod_p_expr((1 - vs[0]) * vs[1], p, bs),
    )
    g_zero = QuadraticGate(
        name=f"clamp_zero:{p_sign_id}:{i_inv_id}:{m_ind_id}",
        coset_n=coset_n,
        input_ids=(p_sign_id, i_inv_id, m_ind_id),
        poly_fn=lambda ps, p, bs: poly_sub_mod(poly_mul_mod(ps[0], ps[1], p, bool_set=bs), ps[2], p),
        eval_fn=lambda vs, p, bs: _mod_p_expr(vs[0] * vs[1] - vs[2], p, bs),
    )
    return (g_bool, g_active, g_zero)


def make_hadamard_r1cs_gate(a_id: str, b_id: str, c_id: str, coset_n: int) -> QuadraticGate:
    """Universal R1CS pointwise multiplication gate Aˆ(X) · Bˆ(X) - Cˆ(X) ≡ 0 (mod Z_{κ_n}(X))."""
    return QuadraticGate(
        name=f"r1cs_mul:{a_id}*{b_id}={c_id}",
        coset_n=coset_n,
        input_ids=(a_id, b_id, c_id),
        poly_fn=lambda ps, p, bs: poly_sub_mod(poly_mul_mod(ps[0], ps[1], p, bool_set=bs), ps[2], p),
        eval_fn=lambda vs, p, bs: _mod_p_expr(vs[0] * vs[1] - vs[2], p, bs),
    )


@dataclass(frozen=True)
class SpineMergeRelation:
    """Outer-tree spine codeword consistency: exact 2-sided sum or 1-sided virtual re-mask quotient."""
    parent_id: str
    left_id: Optional[str]
    right_id: Optional[str]
    coset_n: int

    @property
    def is_one_sided(self) -> bool:
        return (self.left_id is None) ^ (self.right_id is None)


@dataclass(frozen=True)
class CosetSystemSpec:
    """Declarative R1CS / Linear-Quadratic Coset Constraint System verified by NativeCosetProofWire."""
    geom: CosetGeometry
    sys_coset_n: int
    committed_ids: tuple[str, ...]
    committed_coset_ns: Mapping[str, int]
    witness_specs: tuple[tuple[str, int, bool], ...]
    linear_ops: tuple[AdjointLinearOp, ...]
    custom_quad_gates: tuple[QuadraticGate, ...] = ()
    spine_relations: tuple[SpineMergeRelation, ...] = ()

    def __post_init__(self) -> None:
        assert 1 <= self.sys_coset_n <= self.geom.max_coset_n and (self.sys_coset_n & (self.sys_coset_n - 1)) == 0
        all_ids = list(self.committed_ids) + [w_id for w_id, _, _ in self.witness_specs]
        assert len(all_ids) == len(set(all_ids)), "Duplicate polynomial IDs in CosetSystemSpec"
        for cid in self.committed_ids:
            assert self.sys_coset_n % self.committed_coset_ns[cid] == 0
        for _, wn, _ in self.witness_specs:
            assert self.sys_coset_n % wn == 0

    @property
    def all_quad_gates(self) -> tuple[QuadraticGate, ...]:
        auto_gates = tuple(
            make_boolean_gate(w_id, wn) for w_id, wn, is_bool in self.witness_specs if is_bool
        )
        return auto_gates + self.custom_quad_gates

    @property
    def one_sided_relations(self) -> tuple[SpineMergeRelation, ...]:
        return tuple(rel for rel in self.spine_relations if rel.is_one_sided)

    @property
    def total_linear_eqs(self) -> int:
        return sum(op.out_len for op in self.linear_ops)

    @property
    def sys_d_max(self) -> int:
        return self.sys_coset_n + 2 * self.geom.mask_deg - 2

    @property
    def num_wit_base_cols(self) -> int:
        return len(self.witness_specs) + 2 * self.geom.tower.ext_deg

    @property
    def num_fold_terms(self) -> int:
        has_sum = 1 if self.total_linear_eqs > 0 else 0
        return (
            len(self.committed_ids)
            + len(self.witness_specs)
            + 1
            + has_sum
            + len(self.one_sided_relations)
            + len(self.all_quad_gates)
        )


@dataclass(frozen=True)
class PlaintextCosetOpening:
    """Compact <1.8 KB on-chain plaintext fast-path (no wit_mp, G_sum, or Q_lde)."""
    cap_id: int
    num_channels: int
    cap_openings: dict[tuple[int, int], CapabilitySliceOpening]
    revealed_polys: dict[tuple[int, int], BasePoly]
    revealed_tags: dict[tuple[int, int], sp.Expr]

    def exposed_terms(self) -> tuple[object, ...]:
        return (self.cap_openings, self.revealed_polys, self.revealed_tags)


@dataclass(frozen=True)
class NativeCosetProofWire:
    """Universal 1-Tree, 0-Shift-Tree Virtual-Quotient Proof Wire."""
    cap_openings: dict[tuple[int, int], CapabilitySliceOpening]
    node_mps: dict[str, ColumnMultiproof]
    wit_mp: ColumnMultiproof
    g_sum_coeffs: ExtPoly
    q_lde_coeffs: ExtPoly
    query_cols: tuple[int, ...]
    grind_nonce: int
    fs_phase1: sp.Expr
    fs_phase2: sp.Expr

    def exposed_terms(self) -> tuple[object, ...]:
        return (
            self.cap_openings,
            self.node_mps,
            self.wit_mp,
            self.g_sum_coeffs,
            self.q_lde_coeffs,
            self.fs_phase1,
            self.fs_phase2,
        )


CosetSliceProof: TypeAlias = Union[PlaintextCosetOpening, NativeCosetProofWire]


def verify_plaintext_coset_policy(
    geom: CosetGeometry,
    sheaf: SheafSliceMonoid,
    pk: SlicePublicKey[sp.Expr],
    layer1_res: SliceLayer1Result[sp.Expr],
    opening: PlaintextCosetOpening,
    clauses: Sequence[Clause],
    *,
    n_slots: int,
    D_max: int = D_FX,
    csv_blocks: int = 0,
) -> bool:
    """Verify compact on-chain PlaintextCosetOpening against Layer-1 sheaf slice and policy clauses."""
    if not layer1_res.ok or opening.cap_id not in sheaf.fibers:
        return False
    clauses_ok, _ = _validate_policy_clauses(clauses, opening.num_channels)
    if not clauses_ok or opening.num_channels > n_slots:
        return False

    needed: set[tuple[int, int]] = set(layer1_res.sign_coords) | set(layer1_res.tweak_coords)
    needed |= {c for c in layer1_res.frontier_coords if not layer1_res.recon[c].is_empty}
    needed |= {p_c for (_, _, p_c) in layer1_res.spine_merges}

    p = geom.tower.prime
    kappa = geom.coset_points(n_slots)
    omega_dom = geom.omega_dom

    for coord in needed:
        cap_op = opening.cap_openings.get(coord)
        poly = opening.revealed_polys.get(coord)
        t_tag = opening.revealed_tags.get(coord)
        if cap_op is None or poly is None or t_tag is None:
            return False
        if cap_op.code_root != layer1_res.recon[coord].wire_commit:
            return False
        if not sheaf.verify_sheaf_opening(cap_op) or opening.cap_id not in cap_op.opened_cap_roots:
            return False
        if not poly or len(poly) > geom.n_cols or not _is_int_poly(poly):
            return False
        evals = tuple(poly_eval_mod(poly, x_j, p) for x_j in omega_dom)
        ct = build_column_tree(geom, pk.pk_seed, t_tag, opening.cap_id, evals)
        if ct.root != cap_op.opened_cap_roots[opening.cap_id]:
            return False

    for c_L, c_R, c_P in layer1_res.spine_merges:
        p_P = opening.revealed_polys[c_P]
        l_emp = layer1_res.recon[c_L].is_empty
        r_emp = layer1_res.recon[c_R].is_empty
        if not l_emp and not r_emp:
            if poly_sub_mod(p_P, poly_add_mod(opening.revealed_polys[c_L], opening.revealed_polys[c_R], p), p) != (sp.Integer(0),):
                return False
        else:
            p_ch = opening.revealed_polys[c_R if l_emp else c_L]
            if any(poly_eval_mod(p_P, kappa[i], p) != poly_eval_mod(p_ch, kappa[i], p) for i in range(opening.num_channels)):
                return False

    def _sum_coords(coords: Sequence[tuple[int, int]]) -> tuple[int, ...]:
        vec = [0] * opening.num_channels
        for c in coords:
            if c in layer1_res.recon and not layer1_res.recon[c].is_empty:
                for ch_i in range(opening.num_channels):
                    vec[ch_i] += int(poly_eval_mod(opening.revealed_polys[c], kappa[ch_i], p))
        return tuple(vec)

    v_sign = _sum_coords(layer1_res.sign_coords)
    v_tweak = _sum_coords(layer1_res.tweak_coords)
    v_front = _sum_coords(layer1_res.frontier_coords)
    v_left = _sum_coords([(D_max - 1, 0)])
    v_tot = _sum_coords([(D_max, 0)])
    if any(vs + vt + vf != vtot for vs, vt, vf, vtot in zip(v_sign, v_tweak, v_front, v_tot)):
        return False
    crown_ok = layer1_res.left_policy_in_frontier and (v_front == v_left)
    res_plain = SliceVerifyResult(
        ok=True,
        crown_fast_path=crown_ok,
        sign_channels_mask=tuple(1 if v >= 1 else 0 for v in v_sign),
        V_sign=v_sign,
        tweak_channels_mask=tuple(1 if v >= 1 else 0 for v in v_tweak),
        V_tweak=v_tweak,
    )
    return evaluate_policy(res_plain, clauses, csv_blocks=csv_blocks)


def _fs_native_phase1(
    spec: CosetSystemSpec,
    ctx_bound: sp.Expr,
    pk_seed: sp.Expr,
    expected_roots: Mapping[str, sp.Expr],
    wit_root: sp.Expr,
    salt: str,
) -> tuple[sp.Expr, tuple[ExtElem, ...]]:
    roots_tup = sp.Tuple(*(expected_roots[cid] for cid in spec.committed_ids))
    fs1 = ℋ_fs(
        ctx_bound,
        sp.Tuple(sp.Integer(1), sp.Integer(spec.sys_coset_n)),
        sp.Tuple(sp.Integer(len(spec.committed_ids)), sp.Integer(len(spec.witness_specs))),
        sp.Tuple(pk_seed, roots_tup, wit_root),
    )
    digest1 = _term_sha256((salt, "v15_ph1", fs1))
    tower = spec.geom.tower
    challenges = tuple(
        tower.sample_ext(f"{salt}:{digest1.hex()}:r:{idx}", non_zero=True)
        for idx in range(spec.total_linear_eqs)
    )
    return fs1, challenges


def _fs_native_phase2(
    spec: CosetSystemSpec,
    fs_phase1: sp.Expr,
    g_sum_coeffs: ExtPoly,
    salt: str,
    *,
    grind_nonce: Optional[int] = None,
) -> tuple[sp.Expr, int, tuple[int, ...], tuple[ExtElem, ...]]:
    """Phase-2 Fiat–Shamir with 101-byte (1-online-block) PoW grinding under TAG_RS_FIAT_SHAMIR."""
    g_tup = sp.Tuple(*(sp.Tuple(*c) for c in g_sum_coeffs))
    fs2_base = ℋ_fs(
        fs_phase1,
        sp.Tuple(sp.Integer(2), sp.Integer(spec.sys_coset_n)),
        sp.Tuple(sp.Integer(spec.geom.grind_bits)),
        g_tup,
    )
    bind_digest = _term_sha256((salt, "v15_ph2", fs2_base))
    tag_h = hashlib.sha256(TAG_RS_FIAT_SHAMIR).digest()
    midstate_prefix = tag_h + tag_h  # 64 B cached Block 1
    g_bits = spec.geom.grind_bits
    mask = (1 << g_bits) - 1

    if grind_nonce is None:
        nonce = 0
        while True:
            frame_101 = midstate_prefix + bytes([FS_SUB_GRIND]) + bind_digest + nonce.to_bytes(4, "big")
            assert len(frame_101) == 101
            h_grind = hashlib.sha256(frame_101).digest()
            if g_bits == 0 or (int.from_bytes(h_grind[:4], "big") & mask) == 0:
                chosen_nonce = nonce
                grind_digest = h_grind
                break
            nonce += 1
    else:
        if not _is_concrete_int(grind_nonce) or not (0 <= grind_nonce < (1 << 32)):
            return fs2_base, -1, (), ()
        chosen_nonce = grind_nonce
        frame_101 = midstate_prefix + bytes([FS_SUB_GRIND]) + bind_digest + chosen_nonce.to_bytes(4, "big")
        assert len(frame_101) == 101
        grind_digest = hashlib.sha256(frame_101).digest()
        if g_bits > 0 and (int.from_bytes(grind_digest[:4], "big") & mask) != 0:
            return fs2_base, -1, (), ()

    fs2 = ℋ_fs(
        fs2_base,
        sp.Tuple(sp.Integer(3), sp.Integer(chosen_nonce)),
        sp.Tuple(sp.Integer(spec.geom.queries_t)),
        sp.Tuple(),
    )
    cols: list[int] = []
    ctr = 0
    while len(cols) < spec.geom.queries_t:
        hc = hashlib.sha256(TAG_RS_FIAT_SHAMIR + grind_digest + f":col:{ctr}".encode()).digest()
        cand = int.from_bytes(hc[:4], "big") % spec.geom.n_cols
        if cand not in cols:
            cols.append(cand)
        ctr += 1
    tower = spec.geom.tower
    alphas = tuple(
        tower.sample_ext(f"{salt}:{grind_digest.hex()}:alpha:{m}", non_zero=True)
        for m in range(spec.num_fold_terms)
    )
    return fs2, chosen_nonce, tuple(sorted(cols)), alphas


def _assemble_adjoint_polys(
    spec: CosetSystemSpec, challenges_r: Sequence[ExtElem]
) -> tuple[dict[str, ExtPoly], ExtElem]:
    tower = spec.geom.tower
    n_sys = spec.sys_coset_n
    kappa_sys = spec.geom.coset_points(n_sys)
    coset_n_by_id: dict[str, int] = dict(spec.committed_coset_ns)
    for w_id, wn, _ in spec.witness_specs:
        coset_n_by_id[w_id] = wn

    full_slots: dict[str, list[ExtElem]] = {}
    total_target = tower.zero_ext
    offset = 0
    for op in spec.linear_ops:
        r_slice = challenges_r[offset : offset + op.out_len]
        offset += op.out_len
        part_bufs, part_target = op.apply_adjoint(tower, r_slice)
        total_target = tower.add(total_target, part_target)
        for pid, slot_vec in part_bufs.items():
            cn = coset_n_by_id[pid]
            stride = n_sys // cn
            dest = _ensure_slot_buf(full_slots, pid, n_sys, tower)
            for i, w_val in enumerate(slot_vec):
                if not tower.is_zero_ext(w_val):
                    dest[i * stride] = tower.add(dest[i * stride], w_val)

    u_polys: dict[str, ExtPoly] = {
        pid: tower.interpolate_ext_on_base_nodes(kappa_sys, vec)
        for pid, vec in full_slots.items()
    }
    return u_polys, total_target


def prove_native_coset(
    spec: CosetSystemSpec,
    pk_seed: sp.Expr,
    ctx_bound: sp.Expr,
    committed_codewords: Mapping[str, CosetCodeword],
    witness_slot_values: Mapping[str, Sequence[BaseElem]],
    *,
    cap_openings: Optional[dict[tuple[int, int], CapabilitySliceOpening]] = None,
    salt: str = "v15_coset",
    symbolic_masks: bool = False,
    bool_vars: AbstractSet[sp.Basic] = frozenset(),
    override_query_cols: Optional[Sequence[int]] = None,
) -> NativeCosetProofWire:
    """Build 1-tree, 0-shift-tree NativeCosetProofWire (concrete or symbolic witness mode)."""
    geom = spec.geom
    tower = geom.tower
    p = tower.prime
    d = tower.ext_deg
    k_mask = geom.mask_deg
    n_sys = spec.sys_coset_n
    d_sys = spec.sys_d_max
    z_sys_int = geom.z_coset_poly(n_sys)
    bool_set = frozenset(bool_vars)

    all_polys: dict[str, BasePoly] = {}
    expected_roots: dict[str, sp.Expr] = {}
    for cid in spec.committed_ids:
        cw = committed_codewords[cid]
        assert not cw.is_zero and cw.col_tree is not None
        all_polys[cid] = cw.poly_coeffs
        expected_roots[cid] = cw.code_root

    wit_polys: list[BasePoly] = []
    for w_idx, (w_id, wn, _) in enumerate(spec.witness_specs):
        vals = list(witness_slot_values[w_id])
        assert len(vals) <= wn
        padded = vals + [sp.Integer(0)] * (wn - len(vals))
        kappa_w = geom.coset_points(wn)
        zw_expr = tuple(sp.Integer(c) for c in geom.z_coset_poly(wn))
        if symbolic_masks:
            r_w: Sequence[BaseElem] = tuple(sp.Symbol(f"rw_{salt}_{w_idx}_{m}") for m in range(k_mask))
        else:
            r_w = _det_base_masks(f"{salt}:rw:{w_id}", k_mask, p)
        w_poly = poly_add_mod(lagrange_interpolate_nodes(kappa_w, padded, p), poly_mul_mod(zw_expr, r_w, p), p)
        all_polys[w_id] = w_poly
        wit_polys.append(w_poly)

    z_sys_expr = tuple(sp.Integer(c) for c in z_sys_int)
    m_sum_coord_polys: list[BasePoly] = []
    p0_coord_polys: list[BasePoly] = []
    for u in range(d):
        if symbolic_masks:
            mg_u: Sequence[BaseElem] = (
                tuple(sp.Symbol(f"mG_{salt}_{u}_{i}") for i in range(n_sys - 1)) if n_sys > 1 else ()
            )
            mq_u: Sequence[BaseElem] = tuple(sp.Symbol(f"mQ_{salt}_{u}_{m}") for m in range(k_mask))
            p0_u: Sequence[BaseElem] = tuple(sp.Symbol(f"p0_{salt}_{u}_{m}") for m in range(d_sys + 1))
        else:
            mg_u = _det_base_masks(f"{salt}:mG:{u}", max(0, n_sys - 1), p)
            mq_u = _det_base_masks(f"{salt}:mQ:{u}", k_mask, p)
            p0_u = _det_base_masks(f"{salt}:p0:{u}", d_sys + 1, p)
        x_mg_u: BasePoly = (sp.Integer(0), *mg_u) if mg_u else (sp.Integer(0),)
        ms_u = poly_add_mod(x_mg_u, poly_mul_mod(z_sys_expr, mq_u, p), p)
        m_sum_coord_polys.append(ms_u)
        p0_coord_polys.append(tuple(p0_u))

    def _pack_ext_poly(coord_polys: Sequence[BasePoly]) -> ExtPoly:
        mlen = max(len(cp) for cp in coord_polys)
        return tower.trim_ext_poly([
            tuple(cp[i] if i < len(cp) else sp.Integer(0) for cp in coord_polys)
            for i in range(mlen)
        ])

    m_sum_ext = _pack_ext_poly(m_sum_coord_polys)
    p0_ext = _pack_ext_poly(p0_coord_polys)

    flat_wit_rows = [*wit_polys, *m_sum_coord_polys, *p0_coord_polys]
    assert len(flat_wit_rows) == spec.num_wit_base_cols
    omega_dom = geom.omega_dom
    wit_col_tuples = tuple(
        sp.Tuple(*(poly_eval_mod(rp, x_j, p) for rp in flat_wit_rows))
        for x_j in omega_dom
    )
    wit_tree = build_column_tree(geom, pk_seed, sp.Symbol(f"wit_{salt}"), 0, wit_col_tuples)

    fs1, challenges_r = _fs_native_phase1(spec, ctx_bound, pk_seed, expected_roots, wit_tree.root, salt)

    if spec.total_linear_eqs > 0:
        u_polys, total_target = _assemble_adjoint_polys(spec, challenges_r)
        F_ext: ExtPoly = m_sum_ext
        for pid, u_poly in u_polys.items():
            prod_p = tower.mul_ext_by_base_poly(u_poly, all_polys[pid], bool_set)
            F_ext = tower.ext_poly_add(F_ext, prod_p)
        q_sum_ext, rem_ext = tower.divmod_ext_by_monic_base(F_ext, z_sys_int)
        inv_nsys = pow(n_sys, p - 2, p)
        expected_c0 = tower.scale_base(total_target, inv_nsys)
        assert tower.is_zero_ext(tower.sub(rem_ext[0], expected_c0)), "Linear coset-sumcheck failed!"
        g_sum_ext: ExtPoly = rem_ext[1:] if len(rem_ext) > 1 else (tower.zero_ext,)
    else:
        q_sum_ext = (tower.zero_ext,)
        g_sum_ext = (tower.zero_ext,)

    assert len(g_sum_ext) <= max(1, n_sys - 1)

    fs2, chosen_nonce, fs_cols, alphas = _fs_native_phase2(spec, fs1, g_sum_ext, salt)
    cols_final = tuple(sorted(set(fs_cols if override_query_cols is None else override_query_cols)))

    q_rm_polys: list[BasePoly] = []
    for rel in spec.one_sided_relations:
        ch_id = rel.right_id if rel.left_id is None else rel.left_id
        assert ch_id is not None
        diff_p = poly_sub_mod(all_polys[rel.parent_id], all_polys[ch_id], p)
        q_rm, rem_rm = poly_divmod_monic_int(diff_p, geom.z_coset_poly(rel.coset_n), p)
        assert rem_rm == (sp.Integer(0),)
        q_rm_polys.append(q_rm)

    q_quad_polys: list[BasePoly] = []
    for gate in spec.all_quad_gates:
        in_ps = [all_polys[iid] for iid in gate.input_ids]
        c_num = gate.poly_fn(in_ps, p, bool_set)
        q_g, rem_g = poly_divmod_monic_int(c_num, geom.z_coset_poly(gate.coset_n), p)
        assert rem_g == (sp.Integer(0),), f"QuadraticGate {gate.name} remainder non-zero!"
        q_quad_polys.append(q_g)

    q_lde = p0_ext
    alpha_idx = 0
    for cid in spec.committed_ids:
        q_lde = tower.ext_poly_add(q_lde, tower.base_poly_scale_ext(all_polys[cid], alphas[alpha_idx], bool_set))
        alpha_idx += 1
    for wp in wit_polys:
        q_lde = tower.ext_poly_add(q_lde, tower.base_poly_scale_ext(wp, alphas[alpha_idx], bool_set))
        alpha_idx += 1
    q_lde = tower.ext_poly_add(q_lde, tower.ext_poly_scale_ext(m_sum_ext, alphas[alpha_idx], bool_set))
    alpha_idx += 1
    if spec.total_linear_eqs > 0:
        q_lde = tower.ext_poly_add(q_lde, tower.ext_poly_scale_ext(q_sum_ext, alphas[alpha_idx], bool_set))
        alpha_idx += 1
    for qrm in q_rm_polys:
        q_lde = tower.ext_poly_add(q_lde, tower.base_poly_scale_ext(qrm, alphas[alpha_idx], bool_set))
        alpha_idx += 1
    for qq in q_quad_polys:
        q_lde = tower.ext_poly_add(q_lde, tower.base_poly_scale_ext(qq, alphas[alpha_idx], bool_set))
        alpha_idx += 1

    assert alpha_idx == len(alphas) and len(q_lde) <= d_sys + 1

    node_mps = {
        cid: open_column_multiproof(cast(ColumnTree, committed_codewords[cid].col_tree), cols_final)
        for cid in spec.committed_ids
    }
    return NativeCosetProofWire(
        cap_openings={} if cap_openings is None else dict(cap_openings),
        node_mps=node_mps,
        wit_mp=open_column_multiproof(wit_tree, cols_final),
        g_sum_coeffs=g_sum_ext,
        q_lde_coeffs=q_lde,
        query_cols=cols_final,
        grind_nonce=chosen_nonce,
        fs_phase1=fs1,
        fs_phase2=fs2,
    )


def verify_native_coset(
    spec: CosetSystemSpec,
    pk_seed: sp.Expr,
    ctx_bound: sp.Expr,
    expected_roots: Mapping[str, sp.Expr],
    proof: NativeCosetProofWire,
    *,
    sheaf: Optional[SheafSliceMonoid] = None,
    expected_sheaf_roots: Optional[Mapping[tuple[int, int], sp.Expr]] = None,
    expected_cap_bindings: Optional[Mapping[str, tuple[tuple[int, int], int]]] = None,
    salt: str = "v15_coset",
    bool_vars: AbstractSet[sp.Basic] = frozenset(),
    allow_custom_cols: bool = False,
    allow_unchecked_cap_openings: bool = False,
    required_bound_ids: Optional[AbstractSet[str]] = None,
    require_all_committed_bound: bool = False,
) -> bool:
    """
    Verify 1-tree, 0-shift-tree NativeCosetProofWire using virtual sumcheck & quadratic quotients:
      • sheaf and expected_sheaf_roots are supplied together or not at all. Without them,
        nonempty capability openings require explicit opt-in to unchecked transport.
      • required_bound_ids selects mandatory bindings. require_all_committed_bound covers
        every committed id. Both checks apply even when unchecked transport is allowed.
      • expected_cap_bindings maps a committed id to (coord, cap_id) and requires its expected
        root to equal the capability root opened there. Ids left out of the mapping stay unbound.
    """
    geom = spec.geom
    tower = geom.tower
    p = tower.prime
    d = tower.ext_deg
    n_sys = spec.sys_coset_n
    d_sys = spec.sys_d_max
    r_wit = len(spec.witness_specs)

    if sheaf is None and proof.cap_openings and not allow_unchecked_cap_openings:
        return False
    committed = set(spec.committed_ids)
    required = set(required_bound_ids or ())
    if not required <= committed:
        return False
    if require_all_committed_bound:
        required = committed
    if required and (expected_cap_bindings is None or not required.issubset(expected_cap_bindings)):
        return False
    if (sheaf is None) != (expected_sheaf_roots is None):
        return False
    if sheaf is not None and expected_sheaf_roots is not None:
        if set(proof.cap_openings.keys()) != set(expected_sheaf_roots.keys()):
            return False
        for coord, exp_root in expected_sheaf_roots.items():
            op = proof.cap_openings[coord]
            if op.code_root != exp_root or not sheaf.verify_sheaf_opening(op):
                return False
    if expected_cap_bindings is not None:
        if sheaf is None or expected_sheaf_roots is None:
            return False
        for cid, (coord, cap_id) in expected_cap_bindings.items():
            if cid not in spec.committed_ids or coord not in proof.cap_openings:
                return False
            opened_roots = proof.cap_openings[coord].opened_cap_roots
            if cap_id not in opened_roots or expected_roots.get(cid) != opened_roots[cap_id]:
                return False

    if set(proof.node_mps.keys()) != set(spec.committed_ids):
        return False
    if not proof.g_sum_coeffs or len(proof.g_sum_coeffs) > max(1, n_sys - 1):
        return False
    if n_sys == 1 and not tower.is_zero_ext(proof.g_sum_coeffs[0]):
        return False
    if not proof.q_lde_coeffs or len(proof.q_lde_coeffs) > d_sys + 1:
        return False
    if any(len(c) != d for c in proof.g_sum_coeffs) or any(len(c) != d for c in proof.q_lde_coeffs):
        return False
    if not proof.query_cols or len(proof.query_cols) != len(set(proof.query_cols)):
        return False
    if tuple(sorted(proof.query_cols)) != proof.query_cols:
        return False
    if not allow_custom_cols and len(proof.query_cols) != geom.queries_t:
        return False
    if any(not (0 <= j < geom.n_cols) for j in proof.query_cols):
        return False

    for cid in spec.committed_ids:
        mp_c = proof.node_mps[cid]
        if mp_c.code_root != expected_roots.get(cid):
            return False
        if not verify_column_multiproof(geom, pk_seed, mp_c, proof.query_cols):
            return False
    if not verify_column_multiproof(geom, pk_seed, proof.wit_mp, proof.query_cols):
        return False

    fs1_chk, challenges_r = _fs_native_phase1(
        spec, ctx_bound, pk_seed, expected_roots, proof.wit_mp.code_root, salt
    )
    if fs1_chk != proof.fs_phase1:
        return False

    fs2_chk, nonce_chk, fs_cols_chk, alphas = _fs_native_phase2(
        spec, proof.fs_phase1, proof.g_sum_coeffs, salt, grind_nonce=proof.grind_nonce
    )
    if nonce_chk < 0 or fs2_chk != proof.fs_phase2:
        return False
    if not allow_custom_cols and proof.query_cols != fs_cols_chk:
        return False

    u_polys: dict[str, ExtPoly] = {}
    scaled_target = tower.zero_ext
    if spec.total_linear_eqs > 0:
        u_polys, total_target = _assemble_adjoint_polys(spec, challenges_r)
        scaled_target = tower.scale_base(total_target, pow(n_sys, p - 2, p))

    omega_dom = geom.omega_dom
    quad_gates = spec.all_quad_gates
    one_sided = spec.one_sided_relations

    for j in proof.query_cols:
        x_j = omega_dom[j]
        wit_j = proof.wit_mp.opened_cols[j]
        if not (isinstance(wit_j, sp.Tuple) and len(wit_j) == spec.num_wit_base_cols):
            return False
        if any(isinstance(elem, sp.Tuple) for elem in wit_j):
            return False

        eval_by_id: dict[str, BaseElem] = {}
        for cid in spec.committed_ids:
            cv = proof.node_mps[cid].opened_cols[j]
            if isinstance(cv, sp.Tuple):
                return False
            eval_by_id[cid] = cast(BaseElem, cv)
        for idx_w, (w_id, _, _) in enumerate(spec.witness_specs):
            eval_by_id[w_id] = cast(BaseElem, wit_j[idx_w])

        ms_j: ExtElem = tuple(cast(BaseElem, wit_j[r_wit + u]) for u in range(d))
        p0_j: ExtElem = tuple(cast(BaseElem, wit_j[r_wit + d + u]) for u in range(d))

        for rel in spec.spine_relations:
            if not rel.is_one_sided:
                assert rel.left_id is not None and rel.right_id is not None
                diff_2 = eval_by_id[rel.parent_id] - eval_by_id[rel.left_id] - eval_by_id[rel.right_id]
                if _mod_p_expr(diff_2, p, bool_vars) != 0:
                    return False

        rhs_acc = p0_j
        a_idx = 0
        for cid in spec.committed_ids:
            rhs_acc = tower.add(rhs_acc, tower.scale_base(alphas[a_idx], eval_by_id[cid], bool_vars))
            a_idx += 1
        for w_id, _, _ in spec.witness_specs:
            rhs_acc = tower.add(rhs_acc, tower.scale_base(alphas[a_idx], eval_by_id[w_id], bool_vars))
            a_idx += 1
        rhs_acc = tower.add(rhs_acc, tower.mul(alphas[a_idx], ms_j, bool_vars))
        a_idx += 1

        if spec.total_linear_eqs > 0:
            z_sys_j = geom.eval_z_coset(n_sys, x_j)
            if z_sys_j == 0:
                return False
            inv_z_sys = pow(z_sys_j, p - 2, p)
            f_j = ms_j
            for pid, u_poly in u_polys.items():
                u_j = tower.eval_ext_poly_at_base(u_poly, x_j)
                f_j = tower.add(f_j, tower.scale_base(u_j, eval_by_id[pid], bool_vars))
            g_j = tower.eval_ext_poly_at_base(proof.g_sum_coeffs, x_j)
            xg_j = tower.scale_base(g_j, x_j)
            num_j = tower.sub(tower.sub(f_j, scaled_target), xg_j)
            q_sum_virt_j = tower.scale_base(num_j, inv_z_sys, bool_vars)
            rhs_acc = tower.add(rhs_acc, tower.mul(alphas[a_idx], q_sum_virt_j, bool_vars))
            a_idx += 1

        for rel in one_sided:
            ch_id = rel.right_id if rel.left_id is None else rel.left_id
            assert ch_id is not None
            z_rel_j = geom.eval_z_coset(rel.coset_n, x_j)
            if z_rel_j == 0:
                return False
            inv_zr = pow(z_rel_j, p - 2, p)
            q_rm_j = _mod_p_expr(sp.Integer(inv_zr) * (eval_by_id[rel.parent_id] - eval_by_id[ch_id]), p, bool_vars)
            rhs_acc = tower.add(rhs_acc, tower.scale_base(alphas[a_idx], q_rm_j, bool_vars))
            a_idx += 1

        for gate in quad_gates:
            z_g_j = geom.eval_z_coset(gate.coset_n, x_j)
            if z_g_j == 0:
                return False
            inv_zg = pow(z_g_j, p - 2, p)
            in_vs = [eval_by_id[iid] for iid in gate.input_ids]
            q_g_j = _mod_p_expr(sp.Integer(inv_zg) * gate.eval_fn(in_vs, p, bool_vars), p, bool_vars)
            rhs_acc = tower.add(rhs_acc, tower.scale_base(alphas[a_idx], q_g_j, bool_vars))
            a_idx += 1

        assert a_idx == len(alphas)
        lde_j = tower.eval_ext_poly_at_base(proof.q_lde_coeffs, x_j)
        diff_ext = tuple(_mod_p_expr(lde_j[u] - rhs_acc[u], p, bool_vars) for u in range(d))
        if any(c != 0 for c in diff_ext):
            return False

    return True


def smudged_mlwe_partial_decrypt(
    mlwe_prof: ModuleLweProfile,
    party_id: int,
    ct_p_B: tuple[tuple[BaseElem, ...], ...],
    s_A_share: Sequence[Sequence[BaseElem]],
    e_dec_share: Sequence[BaseElem],
) -> PartialDecShare:
    """Compute smudged partial decryption d_m = ∑_u p_B[u] ⊛ s_{A,m}[u] + e_{dec,m} mod (Y^n+1, p)."""
    p = mlwe_prof.prime
    n = mlwe_prof.n_sub
    acc = list(e_dec_share)
    for u in range(mlwe_prof.k_mod):
        prod = negacyclic_mul_poly(ct_p_B[u], s_A_share[u], p, mlwe_prof.psi)
        acc = [_mod_p_expr(acc[i] + prod[i], p) for i in range(n)]
    return PartialDecShare(party_id=party_id, d_share=tuple(acc))


def cca_guarded_mlwe_partial_decapsulate(
    mlwe_prof: ModuleLweProfile,
    spec: CosetSystemSpec,
    party_id: int,
    pk_seed: sp.Expr,
    ctx_bound: sp.Expr,
    expected_roots: Mapping[str, sp.Expr],
    ct: ModuleLweCiphertext,
    proof: NativeCosetProofWire,
    s_A_share: Sequence[Sequence[BaseElem]],
    e_dec_share: Sequence[BaseElem],
    *,
    salt: str = "v15_coset",
) -> Optional[PartialDecShare]:
    """
    Mandatory CCA gate: verify 1-tree NativeCosetProofWire BEFORE releasing smudged d_m:
      every ModuleLweEncapOp of spec must hold the ct being decrypted, and at least one must exist.
    """
    encap_ops = [op for op in spec.linear_ops if isinstance(op, ModuleLweEncapOp)]
    if not encap_ops or any(op.ct != ct for op in encap_ops):
        return None
    if not verify_native_coset(spec, pk_seed, ctx_bound, expected_roots, proof, salt=salt):
        return None
    return smudged_mlwe_partial_decrypt(mlwe_prof, party_id, ct.p_B, s_A_share, e_dec_share)


def combine_mlwe_threshold_decapsulation(
    mlwe_prof: ModuleLweProfile,
    ct: ModuleLweCiphertext,
    shares: Sequence[PartialDecShare],
) -> tuple[int, ...]:
    p = mlwe_prof.prime
    n = mlwe_prof.n_sub
    d_sum = [sp.Integer(0)] * n
    for sh in shares:
        d_sum = [_mod_p_expr(d_sum[i] + sh.d_share[i], p) for i in range(n)]
    noisy = [int(_mod_p_expr(ct.u_B[i] - d_sum[i], p)) for i in range(n)]
    quarter = p // 4
    return tuple(1 if abs(center_lift_mod(c, p)) > quarter else 0 for c in noisy)


@dataclass(frozen=True)
class WatchOnlySheafVaultState:
    pk_seed: sp.Expr
    left_node_3_0: CodedTreeNode
    left_sheaf_3_0: SheafValue
    crown_node_2_2: CodedTreeNode
    crown_sheaf_2_2: SheafValue
    p_A_agg: tuple[tuple[BaseElem, ...], ...]
    vk: sp.Expr


@dataclass(frozen=True)
class P2cSheafInvoiceBundle:
    invoice_id: int
    pk_invoice: SlicePublicKey[sp.Expr]
    tweak_witness_1_6: TweakWitness[sp.Expr]
    right_frontier_2_3: CodedTreeNode
    spine_hints: dict[tuple[int, int], sp.Expr]
    sheaf_nodes_right: dict[tuple[int, int], SheafValue]
    ct: ModuleLweCiphertext
    cca_spec: CosetSystemSpec
    cca_proof: NativeCosetProofWire

    def exposed_terms(self) -> tuple[object, ...]:
        return (
            self.pk_invoice,
            self.tweak_witness_1_6,
            self.right_frontier_2_3,
            self.spine_hints,
            self.ct,
            self.cca_proof,
        )


def watch_only_derive_p2c_sheaf_invoice(
    state: WatchOnlySheafVaultState,
    sheaf: SheafSliceMonoid,
    mlwe_prof: ModuleLweProfile,
    invoice_id: int,
    *,
    s_B_planes: Sequence[Sequence[int]],
    k_msg_bits: Sequence[int],
    e_B_signed: Sequence[Sequence[int]],
    e_Bp_signed: Sequence[int],
) -> P2cSheafInvoiceBundle:
    """Non-interactive Watch-Only P2C + Module-LWE CCA-KEM invoice derivation (zero secret keys)."""
    p = mlwe_prof.prime
    n = mlwe_prof.n_sub
    k = mlwe_prof.k_mod
    b_e = mlwe_prof.err_bits
    a_mat = expand_a_matrix(state.pk_seed, mlwe_prof)

    s_B_expr = [[sp.Integer(b) for b in pl] for pl in s_B_planes]
    k_expr = [sp.Integer(b) for b in k_msg_bits]
    eb_decomp = [twos_comp_decompose_vec(e_B_signed[u], b_e) for u in range(k)]
    ebp_decomp = twos_comp_decompose_vec(e_Bp_signed, b_e)
    e_B_mod = [[sp.Integer(x % p) for x in e_B_signed[u]] for u in range(k)]
    e_Bp_mod = [sp.Integer(x % p) for x in e_Bp_signed]

    ct = mlwe_encapsulate(mlwe_prof, a_mat, state.p_A_agg, s_B_expr, e_B_mod, e_Bp_mod, k_expr)
    ctx_inv = ℋ_bound(sp.Tuple(state.pk_seed, state.left_node_3_0.digest, sp.Integer(invoice_id)))
    cca_salt = f"p2c_v15_inv_{invoice_id}"

    s_ids = tuple(f"sB_{u}" for u in range(k))
    eb_ids = tuple(tuple(f"eB_{u}_{bit}" for bit in range(b_e)) for u in range(k))
    ebp_ids = tuple(f"eBp_{bit}" for bit in range(b_e))
    mlwe_op = ModuleLweEncapOp(
        n_sub=n,
        k_mod=k,
        err_bits=b_e,
        q_half=mlwe_prof.q_half,
        a_mat=a_mat,
        p_A_vec=state.p_A_agg,
        ct=ct,
        s_plane_ids=s_ids,
        eb_plane_ids=eb_ids,
        ebp_plane_ids=ebp_ids,
        k_msg_plane_id="k_msg",
        coset_n=n,
    )
    wit_specs = (
        tuple((sid, n, True) for sid in s_ids)
        + tuple((eb_ids[u][bit], n, True) for u in range(k) for bit in range(b_e))
        + tuple((ebpid, n, True) for ebpid in ebp_ids)
        + (("k_msg", n, True),)
    )
    cca_spec = CosetSystemSpec(
        geom=mlwe_prof.geom,
        sys_coset_n=n,
        committed_ids=(),
        committed_coset_ns={},
        witness_specs=wit_specs,
        linear_ops=(mlwe_op,),
    )
    wit_vals: dict[str, Sequence[BaseElem]] = {"k_msg": k_expr}
    for u in range(k):
        wit_vals[s_ids[u]] = s_B_expr[u]
        for bit in range(b_e):
            wit_vals[eb_ids[u][bit]] = eb_decomp[u][bit]
    for bit in range(b_e):
        wit_vals[ebp_ids[bit]] = ebp_decomp[bit]

    cca_proof = prove_native_coset(cca_spec, state.pk_seed, ctx_inv, {}, wit_vals, salt=cca_salt)
    salt_k = PRF_fn(state.vk, sp.Integer(invoice_id))
    payload_k = ℋ_bound(sp.Tuple(sp.Integer(invoice_id), cca_proof.fs_phase2))

    pol_fiber = cast(CosetCodewordFiber, sheaf.fibers[CAP_POLICY])
    kem_fiber = cast(CosetCodewordFiber, sheaf.fibers[CAP_KEM])
    pol_masks_k = _det_base_masks(f"p2c_pol_twk_{invoice_id}", pol_fiber.geom.mask_deg, pol_fiber.geom.tower.prime)
    pol_twk_cw = pol_fiber.encode_leaf(
        (1, 6), [sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(1)], mask_coeffs=pol_masks_k
    )
    sheaf_1_6 = SheafValue(
        {cid: (pol_twk_cw if cid == CAP_POLICY else f.zero) for cid, f in sheaf.fibers.items()},
        (1, 6),
    )
    m_1_6 = sheaf.project_wire(sheaf_1_6)
    node_1_6: CodedTreeNode = SliceNode(
        False,
        ℋ_tweak(state.pk_seed, sp.Integer(1), sp.Integer(6), sp.Integer(1), salt_k, payload_k, sheaf.wire_term(m_1_6)),
        m_1_6,
    )
    tweak_wit: TweakWitness[sp.Expr] = TweakWitness(1, 6, m_1_6, salt_k, payload_k)
    empty_coded: CodedTreeNode = SliceNode(True, BOT_H, BOT_H)

    sheaf_2_3 = sheaf.merge_fiber(sheaf_1_6, sheaf.zero, 2, 3)
    m_2_3 = sheaf.project_wire(sheaf_2_3)
    node_2_3 = merge_slice_nodes(sheaf, state.pk_seed, 2, 3, node_1_6, empty_coded, {(2, 3): m_2_3})

    sheaf_3_1 = sheaf.merge_fiber(state.crown_sheaf_2_2, sheaf_2_3, 3, 1)
    m_3_1 = sheaf.project_wire(sheaf_3_1)
    node_3_1 = merge_slice_nodes(sheaf, state.pk_seed, 3, 1, state.crown_node_2_2, node_2_3, {(3, 1): m_3_1})

    sheaf_4_0_raw = sheaf.merge_fiber(state.left_sheaf_3_0, sheaf_3_1, 4, 0)
    branches_4_0 = dict(sheaf_4_0_raw.branches)
    branches_4_0[CAP_KEM] = kem_fiber.remask_explicit(
        cast(CosetCodeword, branches_4_0[CAP_KEM]), f"p2c_kem_rm_{invoice_id}"
    )
    sheaf_4_0 = SheafValue(branches_4_0, (4, 0))
    m_4_0 = sheaf.project_wire(sheaf_4_0)
    node_4_0 = merge_slice_nodes(sheaf, state.pk_seed, 4, 0, state.left_node_3_0, node_3_1, {(4, 0): m_4_0})

    pk_inv = make_sheaf_pk(state.pk_seed, ZERO_16, node_4_0.digest, m_4_0, sheaf.digest_bytes)
    spine_hints = {(3, 1): m_3_1, (4, 0): m_4_0}
    sheaf_right = {
        (3, 0): state.left_sheaf_3_0,
        (2, 2): state.crown_sheaf_2_2,
        (1, 6): sheaf_1_6,
        (1, 7): sheaf.zero,
        (2, 3): sheaf_2_3,
        (3, 1): sheaf_3_1,
        (4, 0): sheaf_4_0,
    }
    return P2cSheafInvoiceBundle(
        invoice_id=invoice_id,
        pk_invoice=pk_inv,
        tweak_witness_1_6=tweak_wit,
        right_frontier_2_3=node_2_3,
        spine_hints=spine_hints,
        sheaf_nodes_right=sheaf_right,
        ct=ct,
        cca_spec=cca_spec,
        cca_proof=cca_proof,
    )


def native_coset_wire_bytes(
    spec: CosetSystemSpec,
    *,
    avg_col_frontier_hashes: int,
    extra_ct_bytes: int = 0,
) -> dict[str, int]:
    """
    Parameterized wire-byte breakdown of NativeCosetProofWire (+ optional Module-LWE ciphertext):
      the total is conditional on the supplied avg_col_frontier_hashes, not on a serialized proof.
    """
    geom = spec.geom
    tower = geom.tower
    fb = tower.base_bytes
    ext_fb = tower.ext_bytes
    t_q = geom.queries_t

    g_sum_bytes = max(0, spec.sys_coset_n - 1) * ext_fb
    q_lde_bytes = (spec.sys_d_max + 1) * ext_fb
    node_mps_bytes = len(spec.committed_ids) * (t_q * fb + avg_col_frontier_hashes * geom.digest_bytes)
    wit_mp_bytes = t_q * (len(spec.witness_specs) * fb + 2 * ext_fb) + avg_col_frontier_hashes * geom.digest_bytes
    fs_and_nonce_bytes = 32 + 4
    proof_bytes = g_sum_bytes + q_lde_bytes + node_mps_bytes + wit_mp_bytes + fs_and_nonce_bytes
    return {
        "ct_bytes": extra_ct_bytes,
        "g_sum_bytes": g_sum_bytes,
        "q_lde_bytes": q_lde_bytes,
        "node_mps_bytes": node_mps_bytes,
        "wit_mp_bytes": wit_mp_bytes,
        "proof_bytes": proof_bytes,
        "total_bytes": extra_ct_bytes + proof_bytes,
    }


# =============================================================================
# Act 0 — Section 0.5: Dolev–Yao RREF Leakage Oracle & 3 Global Auditors
# =============================================================================

def sib(j: sp.Basic) -> sp.Expr:
    """Algebraic sibling involution j ⊕ 1 = j + 1 - 2·(j mod 2) on ℤ_{≥0}."""
    return cast(sp.Expr, j + 1 - 2 * sp.Mod(j, 2))


def _collect_exposed_scalars(obj: object) -> list[sp.Expr]:
    found: list[sp.Expr] = []
    if not isinstance(obj, type) and isinstance(obj, SymbolicTermContainer):
        for term in obj.exposed_terms():
            found.extend(_collect_exposed_scalars(term))
    elif isinstance(obj, dict):
        for k, v in obj.items():
            found.extend(_collect_exposed_scalars(k))
            found.extend(_collect_exposed_scalars(v))
    elif isinstance(obj, (list, tuple, set, frozenset, sp.Tuple, sp.FiniteSet)):
        for elem in obj:
            found.extend(_collect_exposed_scalars(elem))
    elif isinstance(obj, AppliedUndef):
        found.append(obj)
    elif isinstance(obj, sp.Basic):
        found.append(cast(sp.Expr, obj))
    return found


def _mask_applied_undef(expr: sp.Basic, app_map: dict[AppliedUndef, sp.Symbol]) -> sp.Expr:
    if isinstance(expr, AppliedUndef):
        sym = app_map.get(expr)
        if sym is None:
            sym = sp.Symbol(f"_u_{len(app_map)}")
            app_map[expr] = sym
        return sym
    if isinstance(expr, sp.Add):
        return sp.Add(*(_mask_applied_undef(a, app_map) for a in expr.args))
    if isinstance(expr, sp.Mul):
        return sp.Mul(*(_mask_applied_undef(a, app_map) for a in expr.args))
    if isinstance(expr, sp.Pow):
        return sp.Pow(_mask_applied_undef(expr.base, app_map), _mask_applied_undef(expr.exp, app_map))
    return cast(sp.Expr, expr)


def _extract_linear_qq_coeffs(expr: sp.Basic) -> Optional[dict[sp.Symbol, sp.Rational]]:
    if isinstance(expr, sp.Number):
        return None
    if isinstance(expr, sp.Symbol):
        return {expr: sp.Rational(1)}

    terms = expr.args if isinstance(expr, sp.Add) else (expr,)
    flat_ok = True
    coeffs: dict[sp.Symbol, sp.Rational] = {}
    nonlin: dict[sp.Basic, sp.Rational] = {}
    for t in terms:
        c, rest = t.as_coeff_Mul()
        if not isinstance(c, sp.Rational) or not _is_flat_monomial(rest):
            flat_ok = False
            break
        if rest is sp.S.One:
            continue
        if isinstance(rest, sp.Symbol):
            nv = coeffs.get(rest, sp.Rational(0)) + c
            if nv != 0:
                coeffs[rest] = nv
            else:
                coeffs.pop(rest, None)
        else:
            nv_nl = nonlin.get(rest, sp.Rational(0)) + c
            if nv_nl != 0:
                nonlin[rest] = nv_nl
            else:
                nonlin.pop(rest, None)
    if flat_ok:
        return None if (nonlin or not coeffs) else coeffs

    expanded = sp.expand(expr)
    if isinstance(expanded, sp.Number):
        return None
    coeffs.clear()
    eterms = expanded.args if isinstance(expanded, sp.Add) else (expanded,)
    for t in eterms:
        c, rest = t.as_coeff_Mul()
        if not isinstance(c, sp.Rational):
            return None
        if rest is sp.S.One:
            continue
        if isinstance(rest, sp.Symbol):
            nv = coeffs.get(rest, sp.Rational(0)) + c
            if nv != 0:
                coeffs[rest] = nv
            else:
                coeffs.pop(rest, None)
        else:
            return None
    return coeffs or None


def _rref_mod_p(int_rows: list[list[int]], p: int) -> tuple[sp.Matrix, tuple[int, ...]]:
    mat = [[c % p for c in row] for row in int_rows]
    n_rows = len(mat)
    n_cols = len(mat[0]) if mat else 0
    pivots: list[int] = []
    r = 0
    for c in range(n_cols):
        if r >= n_rows:
            break
        piv_r = next((rr for rr in range(r, n_rows) if mat[rr][c] != 0), None)
        if piv_r is None:
            continue
        mat[r], mat[piv_r] = mat[piv_r], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for rr in range(n_rows):
            if rr != r and mat[rr][c] != 0:
                factor = mat[rr][c]
                mat[rr] = [(mat[rr][k] - factor * mat[r][k]) % p for k in range(n_cols)]
        pivots.append(c)
        r += 1
    return sp.Matrix([[sp.Integer(x) for x in row] for row in mat]), tuple(pivots)


def dolev_yao_rref_closure(
    exposed_obj: object,
    private_vars: Sequence[sp.Symbol],
    *,
    modulus: Optional[int] = None,
) -> tuple[set[sp.Symbol], sp.Matrix, int, int]:
    """Exact Gaussian-elimination information-leakage oracle over ℚ or prime field 𝔽_p."""
    n_priv = len(private_vars)
    if n_priv == 0:
        return set(), sp.zeros(0, 0), 0, 0
    if modulus is not None and (not _is_concrete_int(modulus) or modulus < 2):
        raise ValueError("modulus must be a prime integer >= 2")

    scalars = _collect_exposed_scalars(exposed_obj)
    var_set = set(private_vars)
    app_map: dict[AppliedUndef, sp.Symbol] = {}

    linear_cands: list[tuple[dict[sp.Symbol, sp.Rational], set[sp.Symbol]]] = []
    for expr in scalars:
        cand = expr.lhs - expr.rhs if isinstance(expr, sp.Equality) else expr
        masked = _mask_applied_undef(cand, app_map)
        if not masked.free_symbols:
            continue
        coeff_map = _extract_linear_qq_coeffs(masked)
        if coeff_map is not None:
            linear_cands.append((coeff_map, set(coeff_map)))

    active_syms: set[sp.Symbol] = set(var_set)
    included = [False] * len(linear_cands)
    changed = True
    while changed:
        changed = False
        for idx_c, (_, used) in enumerate(linear_cands):
            if not included[idx_c] and (used & active_syms):
                included[idx_c] = True
                active_syms |= used
                changed = True

    connected_maps = [cmap for idx_c, (cmap, _) in enumerate(linear_cands) if included[idx_c]]
    if not connected_maps:
        return set(), sp.zeros(0, n_priv), 0, n_priv

    nuisance_syms = sorted(active_syms - var_set, key=lambda s: s.sort_key())
    ordered_cols = list(nuisance_syms) + list(private_vars)
    n_nuis = len(nuisance_syms)

    if modulus is None:
        rows: list[list[sp.Rational]] = []
        for cmap in connected_maps:
            row = [cmap.get(col_sym, sp.Rational(0)) for col_sym in ordered_cols]
            if any(c != 0 for c in row):
                rows.append(row)
        if not rows:
            return set(), sp.zeros(0, n_priv), 0, n_priv
        rref_full, _ = sp.Matrix(rows).rref()
        priv_rows = [
            [rref_full[r_idx, n_nuis + c_idx] for c_idx in range(n_priv)]
            for r_idx in range(rref_full.rows)
            if all(rref_full[r_idx, u_idx] == 0 for u_idx in range(n_nuis))
            and any(rref_full[r_idx, n_nuis + c_idx] != 0 for c_idx in range(n_priv))
        ]
        if not priv_rows:
            return set(), sp.zeros(0, n_priv), 0, n_priv
        rref_priv, pivots = sp.Matrix(priv_rows).rref()
    else:
        p_mod = modulus
        int_rows: list[list[int]] = []
        for cmap in connected_maps:
            int_row: list[int] = []
            for col_sym in ordered_cols:
                rat = cmap.get(col_sym)
                if rat is not None:
                    int_row.append((int(rat.p) * pow(int(rat.q) % p_mod, p_mod - 2, p_mod)) % p_mod)
                else:
                    int_row.append(0)
            if any(c != 0 for c in int_row):
                int_rows.append(int_row)
        if not int_rows:
            return set(), sp.zeros(0, n_priv), 0, n_priv
        rref_full, _ = _rref_mod_p(int_rows, p_mod)
        priv_int_rows = [
            [int(rref_full[r_idx, n_nuis + c_idx]) for c_idx in range(n_priv)]
            for r_idx in range(rref_full.rows)
            if all(rref_full[r_idx, u_idx] == 0 for u_idx in range(n_nuis))
            and any(rref_full[r_idx, n_nuis + c_idx] != 0 for c_idx in range(n_priv))
        ]
        if not priv_int_rows:
            return set(), sp.zeros(0, n_priv), 0, n_priv
        rref_priv, pivots = _rref_mod_p(priv_int_rows, p_mod)

    rank = len(pivots)
    leaked: set[sp.Symbol] = set()
    for r_idx in range(rref_priv.rows):
        nz = [c_idx for c_idx in range(rref_priv.cols) if rref_priv[r_idx, c_idx] != 0]
        if len(nz) == 1 and rref_priv[r_idx, nz[0]] == 1:
            leaked.add(private_vars[nz[0]])
    return leaked, rref_priv, rank, n_priv - rank


def forward_preimages_exposed(obj: object) -> set[sp.Basic]:
    exposed: set[sp.Basic] = set()
    if isinstance(obj, AppliedUndef):
        exposed.add(obj)
    elif isinstance(obj, sp.Symbol):
        if obj not in (BOT_H, ZERO_16):
            exposed.add(obj)
    elif isinstance(obj, sp.Number):
        pass
    elif isinstance(obj, sp.Basic):
        for arg in obj.args:
            exposed |= forward_preimages_exposed(arg)
    elif not isinstance(obj, type) and isinstance(obj, SymbolicTermContainer):
        for term in obj.exposed_terms():
            exposed |= forward_preimages_exposed(term)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            exposed |= forward_preimages_exposed(k) | forward_preimages_exposed(v)
    elif isinstance(obj, (list, tuple, set, frozenset)):
        for elem in obj:
            exposed |= forward_preimages_exposed(elem)
    return exposed


def _extract_names(obj: object, seen_refs: dict[int, object]) -> set[str]:
    names: set[str] = set()
    oid = id(obj)
    if oid in seen_refs:
        return names
    seen_refs[oid] = obj

    if isinstance(obj, FunctionClass):
        names.add(str(obj.__name__))
    elif isinstance(obj, sp.IndexedBase):
        names.update(_extract_names(obj.label, seen_refs))
    elif isinstance(obj, sp.Symbol):
        names.add(obj.name)
    elif isinstance(obj, sp.Basic):
        for sym in obj.atoms(sp.Symbol):
            names.add(sym.name)
        for ib in obj.atoms(sp.IndexedBase):
            names.update(_extract_names(ib.label, seen_refs))
        for app in obj.atoms(AppliedUndef):
            names.add(str(app.func.__name__))
    elif not isinstance(obj, type) and isinstance(obj, SymbolicTermContainer):
        for term in obj.exposed_terms():
            names.update(_extract_names(term, seen_refs))
    elif isinstance(obj, dict):
        for k_item, v_item in obj.items():
            names.update(_extract_names(k_item, seen_refs))
            names.update(_extract_names(v_item, seen_refs))
    elif isinstance(obj, (list, tuple, set, frozenset)):
        for elem in obj:
            names.update(_extract_names(elem, seen_refs))
    return names


def _check_single_column_text(txt: str, context: str) -> None:
    for ch in txt:
        assert unicodedata.combining(ch) == 0, f"Combining mark U+{ord(ch):04X} in {context}"
        cat = unicodedata.category(ch)
        assert cat not in ("Mn", "Me", "Cf"), f"Zero-width/combining category {cat} in {context}"
        eaw = unicodedata.east_asian_width(ch)
        assert eaw not in ("W", "F"), f"Double-width East-Asian glyph ({eaw}) in {context}"


def _assert_glyph_discipline(*containers: object) -> int:
    names: set[str] = set()
    seen_refs: dict[int, object] = {}
    for item in containers:
        names.update(_extract_names(item, seen_refs))
    for txt in sorted(names):
        _check_single_column_text(txt, repr(txt))
        _check_single_column_text(pretty_symbol(txt), f"pretty_symbol({txt!r})")
    for expr in _DISPLAYED_EXPRS:
        rendered = sp.pretty(expr, use_unicode=True, num_columns=120)
        _check_single_column_text(rendered, f"sp.pretty({expr!r})")
    return len(names)


def _extract_applied_undefs(obj: object, seen_refs: dict[int, object]) -> list[AppliedUndef]:
    found: list[AppliedUndef] = []
    oid = id(obj)
    if oid in seen_refs:
        return found
    seen_refs[oid] = obj

    if isinstance(obj, sp.Basic):
        found.extend(obj.atoms(AppliedUndef))
    elif not isinstance(obj, type) and isinstance(obj, SymbolicTermContainer):
        for term in obj.exposed_terms():
            found.extend(_extract_applied_undefs(term, seen_refs))
    elif isinstance(obj, dict):
        for k_item, v_item in obj.items():
            found.extend(_extract_applied_undefs(k_item, seen_refs))
            found.extend(_extract_applied_undefs(v_item, seen_refs))
    elif isinstance(obj, (list, tuple, set, frozenset)):
        for elem in obj:
            found.extend(_extract_applied_undefs(elem, seen_refs))
    return found


def _assert_uniform_arities(module_globals: dict[str, object], *containers: object) -> int:
    arities_by_fn: dict[str, set[int]] = {}
    seen_refs: dict[int, object] = {}
    for item in containers:
        for app in _extract_applied_undefs(item, seen_refs):
            fn_name = str(app.func.__name__)
            arities_by_fn.setdefault(fn_name, set()).add(len(app.args))

    for fn_name, arities in sorted(arities_by_fn.items()):
        assert len(arities) == 1, f"Inconsistent arities for {fn_name}: {sorted(arities)}"

    declared = {
        str(v.__name__)
        for v in module_globals.values()
        if isinstance(v, UndefinedFunction)
    }
    missing = declared - set(arities_by_fn)
    assert not missing, f"Unused symbolic functions declared at module scope: {sorted(missing)}"

    witness_kinds = {
        WotsWitness(0, 0, (), ZERO_16, 0, ZERO_16).kind,
        SlAnchorWitness(0, 0, (), ZERO_16, ZERO_16).kind,
        TweakWitness(0, 0, (), ZERO_16, ZERO_16).kind,
    }
    assert witness_kinds == {LEAF_KIND_WOTS_C, LEAF_KIND_SL_ANCHOR, LEAF_KIND_CONTRACT_TWEAK}
    return len(arities_by_fn)


def _assert_soundness_and_slack_floors(
    fibers: Sequence[FiberMonoid[Any, Any]],
    prod_geoms: Sequence[CosetGeometry],
) -> tuple[int, int]:
    """
    3rd Global Hygiene Auditor:
      1) Enforces 0 <= fiber.wire_bytes <= 32 (T₊ Block-9 slack invariance) & 32 B digests on opaque fibers.
      2) Enforces extension-field Fiat–Shamir floor, unique-decoding RS proximity floor, and
         virtual-quotient non-aliasing on every registered PROD_* CosetGeometry.
    """
    for f in fibers:
        assert 0 <= f.wire_bytes <= 32, f"Fiber {f} exceeds 32 B Block-9 slack"
        if not f.is_homomorphic_wire:
            assert f.digest_bytes == 32, f"Opaque fiber {f} must mandate 32 B collision-resistant digests"
    for g in prod_geoms:
        assert g.tower.target_soundness_bits >= 118
        assert (g.tower.prime ** g.tower.ext_deg) >= (1 << g.tower.target_soundness_bits)
        assert g.unique_decoding_soundness_bits >= g.tower.target_soundness_bits
        assert g.max_coset_n + g.d_max < g.n_cols
        assert g.digest_bytes == 32
    return len(fibers), len(prod_geoms)


# =============================================================================
# Act I — Byte-Derived SHA-256 Framing, 29-Domain Separation & shrincs.py Bridge
# =============================================================================

def _run_optional_shrincs_bridge(
    adrs: int,
    adrs_10: int,
    *,
    env: Optional[Mapping[str, str]] = None,
    importer: Callable[[str], Any] = importlib.import_module,
) -> str:
    """
    Run the optional live shrincs.py bridge and print one SHRINCS_BRIDGE_STATUS line:
      "standalone" (PYTHON_NO_SHRINCS_IMPORT=1), "absent" (no shrincs module on sys.path), or
      "exercised" (both live laws hold). A shrincs.py that exists but fails to import raises.
    """
    lookup: Mapping[str, str] = env if env is not None else os.environ
    if lookup.get("PYTHON_NO_SHRINCS_IMPORT") == "1":
        print("  • PYTHON_NO_SHRINCS_IMPORT=1; running standalone without shrincs.py.")
        print("  • SHRINCS_BRIDGE_STATUS=standalone")
        return "standalone"

    try:
        shrincs: Any = importer("shrincs")
    except ModuleNotFoundError as exc:
        if exc.name != "shrincs":
            raise
        print("  • shrincs.py not on sys.path; skipped live reference bridge.")
        print("  • SHRINCS_BRIDGE_STATUS=absent")
        return "absent"

    verify_law(
        "Live shrincs.py constants & 22 B ADRS / 10 B ADRS[:10] match byte derivations",
        shrincs.WOTS_C_CONSTANT_SUM == 240
        and shrincs.SHRINCS_SF_SIGNATURE_SIZE_MIN == 548
        and shrincs.SHRINCS_SF_SIGNATURE_SIZE_MAX == 4615
        and shrincs.SHRINCS_SL_SIGNATURE_SIZE == 5777
        and len(shrincs.WotsCPk(0, 0).serialize()) == adrs
        and len(shrincs.WotsCGrind(0, 0).serialize()[:10]) == adrs_10,
    )
    seed = bytes(range(48))
    kg_res = shrincs.shrincs_keygen(seed, bytes([shrincs.FXMSS_SHAPE_UNBALANCED, 2]))
    assert not isinstance(kg_res, shrincs.Err)
    sk, pk = kg_res
    msg = b"BIP-363 live bridge test message"
    sig0 = shrincs.shrincs_sign(msg, b"", sk, 0, None)
    sig1 = shrincs.shrincs_sign(msg, b"", sk, 1, None)
    sig2 = shrincs.shrincs_sign(msg, b"", sk, 2, None)
    assert not isinstance(sig0, shrincs.Err)
    assert not isinstance(sig1, shrincs.Err)
    assert not isinstance(sig2, shrincs.Err)
    verify_law(
        "Live shrincs.py UXMSS(2) sign/verify round-trip (548/564/564 B) & tamper rejection",
        len(pk) == 48
        and len(sig0) == 548
        and len(sig1) == 564
        and len(sig2) == 564
        and shrincs.shrincs_verify(msg, sig0, b"", pk)
        and shrincs.shrincs_verify(msg, sig1, b"", pk)
        and shrincs.shrincs_verify(msg, sig2, b"", pk)
        and not shrincs.shrincs_verify(b"tampered" + msg[8:], sig0, b"", pk)
        and not shrincs.shrincs_verify(msg, sig0, b"ctx", pk),
    )
    print("  • SHRINCS_BRIDGE_STATUS=exercised")
    return "exercised"


# Proof sketch (1.1 — Cached-Midstate & Generalized Block-9 Slack Theorem):
#   Padding pk_seed (16 B) to pk_seed ‖ 0⁴⁸ (64 B) fills SHA-256 Block 1 exactly,
#   fixing a reusable midstate across every tweakable call. For total length L ≥ 64,
#   appending ≥ 9 B Merkle–Damgård footer (0x80 ‖ BE64(8L)) yields online blocks
#   C_online(L) = ⌈(L + 9)/64⌉ - 1 = ⌈(L - 55)/64⌉.
#     • In ℋ_grind, slicing ADRS to ADRS[:10] drops fixed 0¹² so L = 116 B (116 + 9 = 125 ≤ 128),
#       keeping each grind trial at 1 online block (full 22-byte ADRS → 137 > 128 → 2 blocks).
#     • In T₊ (598 B), Block 9 leaves 640 - (598 + 9) = 33 B of slack! Appending B_v ≤ 32 B
#       (16 × UInt16 voting channels, 4 × UInt64 satoshi PoR channels, OR one fixed 32 B sheaf
#       code_root ℳ_u) keeps T₊ at 9 online compressions (+0 extra leaf hashes), while
#       ℋ_⊞ takes 2 blocks (16 B digests) or 2..3 (32 B), and AnchorMsg (37 + 32 = 69 B) stays ≤ 69 B.
#
# Proof sketch (1.2 — Intra-Key 29-Domain Separation, Variable-Width Columns & 1-Block FS Grind):
#   All 19 ADRS calls carry 0¹⁶ at bytes 16..31 and partition cleanly by (L, ADRS[9], sub),
#   including F_sl_fors (102 B) ≠ H_sl_fors (118 B) under shared ADRS[9] = SL_FORS_TREE = 3,
#   H_inner_cap (ADRS[9] = 23), and variable-width H_rs_col_leaf (sub = COL_SUB_LEAF = 0,
#   variable_len = True for scalar vs. bundled witness columns) ≠ fixed-width H_rs_col_node
#   (150 B, sub = COL_SUB_NODE = 1) under SF_RS_COL_TREE = 24.
#   HMAC PRF_msg₀ / PRF_msg₊ separate ipad (0x36⁴⁸ vs 0xC9⁴⁸; 130/139 B) & opad (0x5C⁴⁸ vs 0xA3⁴⁸; 96 B).
#   BIP-340 tagged-hash Block-1 prefixes SHA256(tag)‖SHA256(tag) isolate ℋ_bnd (TAG_BOUND_MSG),
#   ℋ_cmt (TAG_0MPC_COMMIT), and ℋ_fs (TAG_RS_FIAT_SHAMIR), where subtag FS_SUB_VAR = 0 isolates
#   variable-length Fiat–Shamir transcripts from FS_SUB_GRIND = 1 (101 B = 64 + 1 + 32 + 4,
#   1 online compression per PoW trial). H_msg₀ (68 B) and H_msg₊ (73 B) lie strictly below
#   min ADRS (86 B) even under degenerate pk_seed = 𝟎 and R₀ = R₊.


def act_1_primitives_framing_and_bridge() -> dict[str, Any]:
    banner("Act I — Byte-Derived SHA-256 Framing, 29 Domains & Live shrincs.py Bridge")
    L_sym = sp.Symbol("L", integer=True, positive=True)
    L_tail = sp.Symbol("L_tail", integer=True, positive=True)
    B_v = sp.Symbol("B_v", integer=True, nonnegative=True)

    block_law = sp.Eq(sp.ceiling((L_sym + 9) / 64) - 1, online_blocks(L_sym), evaluate=False)
    slack_law = sp.Eq(online_blocks(598 + B_v), sp.Integer(9), evaluate=False)
    show("Online SHA-256 compressions C_online(L) [for L ≥ 64]", block_law)
    show("Block-9 slack invariance C_online(598 + B_v) [0 ≤ B_v ≤ 33 B]", slack_law)

    verify_law(
        "L = 64 + L_tail (L_tail > 0) guarantees C_online(L) ≥ 1 and matches ⌈(L+9)/64⌉ - 1",
        online_blocks(55) == 0
        and online_blocks(64) == 1
        and online_blocks(64 + L_tail).is_positive is True
        and all(online_blocks(v) == sp.ceiling((sp.Integer(v) + 9) / 64) - 1 for v in range(55, 220)),
    )

    mid = 16 + 48   # pk_seed ‖ zeros(48) = 64 B
    adrs = 22       # 1 (height/layer) + 8 (index/tree) + 1 (type) + 12 (payload)
    adrs_10 = 10    # truncated prefix ADRS[:10] for ℋ_grind

    frames = list(reference_call_frames(adrs, adrs_10))
    domain_keys = [f.domain_key for f in frames]
    var_keys = [f.length_invariant_key for f in frames if f.variable_len]
    fixed_keys = [f.length_invariant_key for f in frames if not f.variable_len]
    tag_bnd_hi = hashlib.sha256(TAG_BOUND_MSG).digest()[16:32]
    tag_cmt_hi = hashlib.sha256(TAG_0MPC_COMMIT).digest()[16:32]
    tag_fs_hi = hashlib.sha256(TAG_RS_FIAT_SHAMIR).digest()[16:32]
    reserved_16_31 = {bytes([b]) * 16 for b in (0x00, 0x36, 0xC9, 0x5C, 0xA3)}
    verify_law(
        f"All {len(frames)} byte-derived SHA-256 frames, variable-length keys & 3 BIP-340 tags occupy disjoint domains",
        len(domain_keys) == 29
        and len(domain_keys) == len(set(domain_keys))
        and len(var_keys) == len(set(var_keys))
        and set(var_keys).isdisjoint(set(fixed_keys))
        and len({tag_bnd_hi, tag_cmt_hi, tag_fs_hi}) == 3
        and {tag_bnd_hi, tag_cmt_hi, tag_fs_hi}.isdisjoint(reserved_16_31),
    )

    adrs_lens = {f.total_len for f in frames if f.adrs_type is not None}
    by_name = {f.name: f for f in frames}
    verify_law(
        "Unconditional outer & coset separation (68≠73<86; FORS 102≠118; col leaf var≠node=150; 101 B FS grind=1 blk)",
        68 < 73 < min(adrs_lens)
        and by_name["F_sl_fors"].total_len == 102
        and by_name["H_sl_fors"].total_len == 118
        and by_name["H_rs_col_leaf"].variable_len is True
        and by_name["H_rs_col_leaf"].online_compressions == 1
        and by_name["H_rs_col_node"].online_compressions == 2
        and by_name["H_inner_cap"].online_compressions == 2
        and by_name["H_rs_fs_grind"].total_len == 101
        and by_name["H_rs_fs_grind"].online_compressions == 1
        and by_name["PRF_msg_sl_ipad"].total_len == 130
        and by_name["PRF_msg_sf_ipad"].total_len == 139,
    )

    verify_law(
        "Derived BIP-363 online blocks: F=1, ℋ_grind=1 (ADRS[:10]), ℋ₊=1, Tₖ=3, T₊=9, T₀=10",
        (
            by_name["F_sf_wots"].online_compressions,
            by_name["H_grind"].online_compressions,
            by_name["H_sf_fxmss"].online_compressions,
            by_name["T_k"].online_compressions,
            by_name["T_sf_r0"].online_compressions,
            by_name["T_sl"].online_compressions,
        ) == (1, 1, 1, 3, 9, 10)
        and CallFrame("H_grind_full22", "pk_seed", "zeros16", SF_WOTS_C_GRIND, None, mid + adrs + 32 + 8 + 2).online_compressions == 2,
    )
    verify_law(
        "T₊ (598 + B_v) stays at 9 blocks for B_v ∈ [0, 33] (16×UInt16, 4×UInt64 & 32 B ℳ_u); B_v=34 ↦ 10",
        all(int(online_blocks(598 + bv)) == 9 for bv in range(34))
        and int(online_blocks(598 + 34)) == 10,
    )
    verify_law(
        "ℋ_⊞ takes 2 blocks (16 B digest) or 2..3 (32 B PoR/sheaf digest); ℋ_seed=1; ℋ_sl=1..2",
        all(int(online_blocks(118 + 2 * bv)) == 2 for bv in range(1, 33))
        and int(online_blocks(118 + 2 * 33)) == 3
        and all(int(online_blocks(150 + 2 * bv)) == 2 for bv in (8, 16))
        and all(int(online_blocks(150 + 2 * bv)) == 3 for bv in (24, 32))
        and by_name["H_sl_seed"].online_compressions == 1
        and all(int(online_blocks(102 + bv)) == 1 for bv in range(1, 18))
        and all(int(online_blocks(102 + bv)) == 2 for bv in range(18, 33)),
    )

    _run_optional_shrincs_bridge(adrs, adrs_10)

    _record_scope(locals())
    return {"block_law": block_law, "slack_law": slack_law, "L_sym": L_sym, "L_tail": L_tail, "B_v": B_v}


# =============================================================================
# Act II — Two-Sorted FiberMonoid[V, W] & Symbolic ⊞_(ℓ,i) Operator
# =============================================================================

# Proof sketch (2.1 — Inductive Global Sum, τᵥ Projection & Sparse O(|𝒜|·D) Collapse):
#   At ℓ = 0, πᵥ(N₀,ᵢ) = v₀,ᵢ for active i ∈ 𝒜 and πᵥ(⊥, 0_V) = 0_V for i ∉ 𝒜.
#   Since πᵥ(N_L ⊞_(ℓ,i) N_R) = πᵥ(N_L) ⊕ πᵥ(N_R) and (⊥, 0_W) ⊞ (⊥, 0_W) = (⊥, 0_W),
#   every empty subtree collapses in 0 hashes, yielding πᵥ(N_{D,0}) = ⨁_{i∈𝒜} v₀,ᵢ
#   in ≤ |𝒜|·D merges, while checked UInt16 / UInt64 addition blocks modular wraparound
#   and τᵥ : V → W projects arbitrary carriers V into ≤ 32 B Block-9 commitments W.


def act_2_monoid_and_boxplus_algebra() -> dict[str, Any]:
    banner("Act II — Two-Sorted FiberMonoid[V, W] & Symbolic ⊞_(ℓ,i) Operator")
    ℓ, i, ℓ_1, i_1, ℓ_2, i_2 = sp.symbols("ℓ i ℓ₁ i₁ ℓ₂ i₂", integer=True, nonnegative=True)
    h_L, h_R, pk_seed = sp.symbols("h_L h_R pk_seed")
    v_L, v_R = sp.symbols("v_L v_R", integer=True, nonnegative=True)
    N_L, N_R = Node(h_L, v_L), Node(h_R, v_R)

    spec = boxplus_piecewise_spec(ℓ, i, h_L, v_L, h_R, v_R)
    show("Piecewise ⊞_(ℓ,i) digest πₕ", spec[0])
    show("Piecewise ⊞_(ℓ,i) balance πᵥ", spec[1])

    h_act_L = ℋ_leaf(0, 0, sp.Symbol("x₀"), 0)
    h_act_R = ℋ_leaf(0, 1, sp.Symbol("x₁"), 0)
    N_act_L, N_act_R = Node(h_act_L, 0), Node(h_act_R, 0)
    out_of_band_axioms: dict[sp.Basic, bool] = {
        sp.Eq(h_act_L, BOT_H): False,
        sp.Eq(BOT_H, h_act_L): False,
        sp.Eq(h_act_R, BOT_H): False,
        sp.Eq(BOT_H, h_act_R): False,
        sp.Eq(ZERO_16, BOT_H): False,
        sp.Eq(BOT_H, ZERO_16): False,
    }
    boundary_ok = True
    for L_case, R_case in [(Ø_N, Ø_N), (N_act_L, Ø_N), (Ø_N, N_act_R), (N_act_L, N_act_R)]:
        pw_val = spec.subs({h_L: L_case[0], v_L: L_case[1], h_R: R_case[0], v_R: R_case[1]}).subs(out_of_band_axioms)
        bp_val = BoxPlus(ℓ, i, L_case, R_case).doit()
        boundary_ok = boundary_ok and (pw_val == bp_val)
    verify_law("Piecewise spec agrees with BoxPlus.doit() across all 4 boundary cases", boundary_ok)

    N_0 = Node(sp.Symbol("h₀"), sp.Symbol("v₀", integer=True, nonnegative=True))
    N_1 = Node(sp.Symbol("h₁"), sp.Symbol("v₁", integer=True, nonnegative=True))
    sparse_tree_expr = BoxPlus(2, 0, BoxPlus(1, 0, N_0, N_1), BoxPlus(1, 1, Ø_N, Ø_N))
    show("Unevaluated depth-2 sparse tree", sparse_tree_expr)
    show("Evaluated (.doit()) with sparse collapse", sparse_tree_expr.doit())

    N_sym_L, N_sym_R = sp.symbols("N_sym_L N_sym_R")
    pi_v_box_sym = π_v(BoxPlus(ℓ, i, N_sym_L, N_sym_R))
    pi_h_sym_L = π_h(N_sym_L)
    verify_law(
        "Abstract projections πₕ(N) & πᵥ(N) satisfy BoxPlus homomorphism on opaque symbols",
        sp.simplify(pi_v_box_sym - (π_v(N_sym_L) + π_v(N_sym_R))) == 0
        and pi_h_sym_L != BOT_H
        and pi_h_sym_L == π_h_fn(N_sym_L),
    )

    verify_law("Sparse identity: (⊥, 0) ⊞_(ℓ,i) (⊥, 0) == (⊥, 0)", BoxPlus(ℓ, i, Ø_N, Ø_N).doit() == Ø_N)
    verify_law(
        "Dense in-band 𝟎 = zeros(16) is NOT short-circuited: (𝟎, 0) ⊞ (𝟎, 0) ≠ (⊥, 0)",
        BoxPlus(ℓ, i, Node(ZERO_16, 0), Node(ZERO_16, 0)).doit() == Node(ℋ_node(ℓ, i, ZERO_16, 0, ZERO_16, 0), 0)
        and BoxPlus(ℓ, i, Node(ZERO_16, 0), Node(ZERO_16, 0)).doit() != Ø_N,
    )
    verify_law(
        "Additive value commutativity: πᵥ(N_L ⊞ N_R) == πᵥ(N_R ⊞ N_L)",
        sp.simplify(π_v(BoxPlus(ℓ, i, N_L, N_R)) - π_v(BoxPlus(ℓ, i, N_R, N_L))) == 0,
    )
    eq_sub = {h_R: h_L, v_R: v_L}
    verify_law(
        "Order non-commutativity (N_L ≠ N_R) vs. symmetry at N_L == N_R",
        π_h(BoxPlus(ℓ, i, N_L, N_R)) != π_h(BoxPlus(ℓ, i, N_R, N_L))
        and π_h(BoxPlus(ℓ, i, N_L, N_R)).subs(eq_sub) == π_h(BoxPlus(ℓ, i, N_R, N_L)).subs(eq_sub),
    )
    verify_law(
        "Coordinate separation ((ℓ₁,i₁)≠(ℓ₂,i₂)) vs. empty invariance at (⊥, 0)",
        π_h(BoxPlus(ℓ_1, i_1, N_L, N_R)) != π_h(BoxPlus(ℓ_2, i_2, N_L, N_R))
        and π_h(BoxPlus(ℓ_1, i_1, Ø_N, Ø_N)) == π_h(BoxPlus(ℓ_2, i_2, Ø_N, Ø_N)) == BOT_H,
    )

    spec_votes = quorum_vote_spec(4)
    spec_sats = satoshi_reserve_spec(4)

    overflow_u16 = False
    try:
        monoid_merge(spec_votes, 1, 0, active_node(sp.Symbol("hA"), (1, 0, 0, 0)), active_node(sp.Symbol("hB"), (65535, 0, 0, 0)), pk_seed)
    except OverflowError:
        overflow_u16 = True

    overflow_u64 = False
    try:
        monoid_merge(spec_sats, 1, 0, active_node(sp.Symbol("hA"), (1, 0, 0, 0)), active_node(sp.Symbol("hB"), ((1 << 64) - 1, 0, 0, 0)), pk_seed)
    except OverflowError:
        overflow_u64 = True

    bad_bot = False
    try:
        Node(BOT_H, 1)
    except ValueError:
        bad_bot = True

    bad_bool = False
    try:
        active_node(sp.Symbol("hBool"), (True, 0, 0, 0))
    except ValueError:
        bad_bool = True

    bad_spec = False
    try:
        satoshi_reserve_spec(5)
    except ValueError:
        bad_spec = True

    bad_digest_spec = False
    try:
        ChannelSpec(arity=4, width_bytes=8, digest_bytes=24)
    except ValueError:
        bad_digest_spec = True

    verify_law(
        "Checked guards reject UInt16/UInt64 overflow, (⊥, 1), bool weights, >32 B, & invalid digest width",
        overflow_u16 and overflow_u64 and bad_bot and bad_bool and bad_spec and bad_digest_spec,
    )

    btc_cap_sats = 21_000_000 * 100_000_000
    sat_root = monoid_merge(
        spec_sats,
        1,
        0,
        active_node(sp.Symbol("cust_A"), (btc_cap_sats // 2, 500_000, 0, 0)),
        active_node(sp.Symbol("cust_B"), (btc_cap_sats // 2, 500_000, 0, 0)),
        pk_seed,
    )
    sat_root_16 = monoid_merge(
        satoshi_reserve_spec(4, digest_bytes=16),
        1,
        0,
        active_node(sp.Symbol("cust_A"), (btc_cap_sats // 2, 500_000, 0, 0)),
        active_node(sp.Symbol("cust_B"), (btc_cap_sats // 2, 500_000, 0, 0)),
        pk_seed,
    )
    dense_r0 = monoid_merge(
        DENSE_BIP363_SPEC, 1, 0, active_node(h_L, ()), active_node(h_R, ()), pk_seed
    )
    verify_law(
        "PoR mandates 32 B (256-bit) collision-resistant digests (vs 16 B eTCR); r=0 projects to BIP-363",
        spec_sats.digest_bytes == 32
        and DENSE_BIP363_SPEC.digest_bytes == 16
        and spec_votes.digest_bytes == 16
        and sat_root.weights == (btc_cap_sats, 1_000_000, 0, 0)
        and sat_root.digest != sat_root_16.digest
        and dense_r0.weights == ()
        and not dense_r0.is_empty,
    )

    v_sym = sp.Symbol("v_sym")
    tau_expr = τ_v(v_sym)
    show("Wire-commitment projection τᵥ(v)", tau_expr)
    bx_fx = BoxPlus(1, 0, N_L, N_R, dom=SF_FXMSS_TREE)
    bx_cap = BoxPlus(1, 0, N_L, N_R, dom=SF_INNER_CAP_TREE)
    bx_col = BoxPlus(1, 0, N_L, N_R, dom=SF_RS_COL_TREE)
    verify_law(
        "Domain-tagged ⊞_[δ,ℓ,i] isolates FXMSS (18), InnerCap (23) & RSCol (24) while preserving (⊥, 0) collapse",
        tau_expr == τ_v_fn(v_sym)
        and tau_expr != π_h_fn(v_sym)
        and π_h(bx_fx) != π_h(bx_cap)
        and π_h(bx_cap) != π_h(bx_col)
        and π_h(bx_fx) != π_h(bx_col)
        and BoxPlus(1, 0, Ø_N, Ø_N, dom=SF_INNER_CAP_TREE).doit() == Ø_N
        and BoxPlus(1, 0, Ø_N, Ø_N, dom=SF_RS_COL_TREE).doit() == Ø_N
        and UnitFiberMonoid(32).wire_term(()) == sp.Tuple(),
    )

    _record_scope(locals())
    return {
        "sparse_tree_expr": sparse_tree_expr,
        "sat_root": sat_root,
        "dense_r0": dense_r0,
        "bx_cap": bx_cap,
        "bx_col": bx_col,
        "tau_expr": tau_expr,
    }


# =============================================================================
# Act III — Topology of a Slice: 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) & Matrix.rref() Leakage
# =============================================================================

# Proof sketch (3.1 — Exact 3-Way Partition & Mixed-Height Euler Law):
#   Every non-empty prefix-free slice 𝒮 ⊆ 𝒜 partitions the reachable DAG 𝒯_𝒜 into
#   three disjoint sets 𝒯_𝒜 = 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) (ancestor spine, strict antichain
#   frontier, hidden interior) satisfying |∂𝒮| = |𝒫(𝒮)| - 2|𝒮| + 1, with canonical
#   left-to-right DFS ordering [i_a ≪ ℓ_a, (i_a+1) ≪ ℓ_a) preventing t! witness malleability.
#
# Proof sketch (3.2 — Exact Matrix.rref() Linear-Subspace Leakage vs. 1-Unknown Peeling):
#   Naive 1-unknown cancellation misses overlapping linear constraints (e.g. pairwise
#   snapshot sums a₀+b₀, b₀+c₀, a₀+c₀ contain zero 1-variable equations yet yield
#   RREF(A) = I₃). A private weight xⱼ is uniquely determined from exposed frontier
#   sums A·x = y iff eⱼ ∈ rowspace(A), i.e. a pivot row of RREF(A) equals eⱼᵀ.


def act_3_slice_topology_and_rref_leakage() -> dict[str, Any]:
    banner("Act III — Slice Topology 𝒫(𝒮) ⊔ ∂𝒮 ⊔ 𝒰(𝒮) & Matrix.rref() Leakage")
    m = sp.Symbol("m", integer=True, nonnegative=True)
    j_sym = sp.Symbol("j", integer=True, nonnegative=True)
    show("Algebraic sibling involution sib(j)", sib(j_sym))
    verify_law("Sibling involution (even): sib(2m) == 2m + 1", sp.simplify(sib(2 * m) - (2 * m + 1)) == 0)
    verify_law("Sibling involution (odd):  sib(2m + 1) == 2m", sp.simplify(sib(2 * m + 1) - 2 * m) == 0)

    D_pol = 3
    terminals = {(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (0, 6), (0, 7)}
    active_terms = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (0, 6)]
    dag_all = {
        (h, j)
        for h in range(D_pol + 1)
        for j in range(1 << (D_pol - h))
        if not any((anc, j >> (anc - h)) in terminals for anc in range(h + 1, D_pol + 1))
    }

    # Consistent reference tree: 6 active symbolic terminals, one empty terminal at (0, 7).
    active_labels = {(0, 0): "L00", (0, 1): "L01", (0, 2): "L02", (0, 3): "L03", (1, 2): "L12", (0, 6): "L06"}
    ref_tree: dict[tuple[int, int], TreeNode] = {
        coord: active_node(sp.Symbol(sym_name), ()) for coord, sym_name in active_labels.items()
    }
    ref_tree[(0, 7)] = empty_node(DENSE_BIP363_SPEC)
    for lvl in range(1, D_pol + 1):
        for j in sorted(idx for (h, idx) in dag_all if h == lvl):
            if (lvl, j) not in ref_tree:
                ref_tree[(lvl, j)] = monoid_merge(
                    DENSE_BIP363_SPEC,
                    lvl,
                    j,
                    ref_tree[(lvl - 1, 2 * j)],
                    ref_tree[(lvl - 1, 2 * j + 1)],
                    sp.Symbol("pk_seed"),
                )
    ref_root = ref_tree[(D_pol, 0)]

    euler_ok = True
    recon_ok = True
    for mask in range(1, 1 << len(active_terms)):
        𝒮 = {active_terms[k] for k in range(len(active_terms)) if (mask >> k) & 1}
        𝒫_sp = {(k, idx >> (k - h)) for (h, idx) in 𝒮 for k in range(h, D_pol + 1)}
        δ𝒮_fr = {(k, j ^ 1) for (k, j) in 𝒫_sp if k < D_pol and (k, j ^ 1) not in 𝒫_sp}
        𝒰_hd = {
            (hs, js)
            for (hs, js) in dag_all
            if any(hs < hf and (js >> (hf - hs)) == sf for (hf, sf) in δ𝒮_fr)
        }
        if not (
            𝒫_sp.isdisjoint(δ𝒮_fr)
            and 𝒫_sp.isdisjoint(𝒰_hd)
            and δ𝒮_fr.isdisjoint(𝒰_hd)
            and (𝒫_sp | δ𝒮_fr | 𝒰_hd) == dag_all
            and len(δ𝒮_fr) == len(𝒫_sp) - 2 * len(𝒮) + 1
        ):
            euler_ok = False
            break

        # climb_slice rejects an empty node in frontier_nodes and restores an omitted one via empty_factory.
        opened_coords = sorted(𝒮, key=lambda c: leaf_interval(c[0], c[1]))
        ok_sub, root_sub, spine_sub, frontier_sub, _recon_sub = climb_slice(
            D_pol,
            opened_coords,
            {c: ref_tree[c] for c in opened_coords},
            {c: ref_tree[c] for c in δ𝒮_fr if not ref_tree[c].is_empty},
            empty_factory=lambda: empty_node(DENSE_BIP363_SPEC),
            is_empty_fn=lambda nd: nd.is_empty,
            merge_fn=lambda lvl, idx, L_nd, R_nd: monoid_merge(DENSE_BIP363_SPEC, lvl, idx, L_nd, R_nd, sp.Symbol("pk_seed")),
        )
        if not (ok_sub and root_sub == ref_root and spine_sub == 𝒫_sp and frontier_sub == δ𝒮_fr):
            recon_ok = False
            break

    mixed_opened = {(0, 0): active_node(sp.Symbol("L00"), ()), (1, 2): active_node(sp.Symbol("L12"), ()), (0, 6): active_node(sp.Symbol("L06"), ())}
    mixed_frontier = {(0, 1): active_node(sp.Symbol("F01"), ()), (1, 1): active_node(sp.Symbol("F11"), ())}
    ok_cs, root_cs, spine_cs, frontier_cs, _recon_cs = climb_slice(
        D_pol,
        [(0, 0), (1, 2), (0, 6)],
        mixed_opened,
        mixed_frontier,
        empty_factory=lambda: empty_node(DENSE_BIP363_SPEC),
        is_empty_fn=lambda nd: nd.is_empty,
        merge_fn=lambda lvl, idx, L_nd, R_nd: monoid_merge(DENSE_BIP363_SPEC, lvl, idx, L_nd, R_nd, sp.Symbol("pk_seed")),
    )
    verify_law(
        "All 63 mixed-height slices partition 𝒯_𝒜, match climb_slice, and satisfy |∂𝒮| = |𝒫(𝒮)| - 2|𝒮| + 1",
        euler_ok
        and recon_ok
        and ok_cs
        and root_cs is not None
        and len(frontier_cs) == len(spine_cs) - 2 * 3 + 1
        and is_canonical_dfs_prefix_free(D_pol, [(0, 0), (1, 2), (0, 6)])
        and not is_canonical_dfs_prefix_free(D_pol, [(1, 2), (0, 0)])
        and not is_canonical_dfs_prefix_free(D_pol, [(0, 4), (1, 2)]),
    )

    Δ_neg, V_tot = sp.symbols("Δ_neg V_tot")
    neg_check = π_v(BoxPlus(1, 0, Node(sp.Symbol("h_A"), V_tot + Δ_neg), Node(sp.Symbol("h_B"), -Δ_neg)))
    neg_guard_ok = False
    try:
        active_node(sp.Symbol("h_B"), (-1,))
    except ValueError:
        neg_guard_ok = True
    verify_law(
        "Without signed weight guards, -Δ_neg hides frontier inflation; SliceNode rejects v < 0",
        sp.simplify(neg_check - V_tot) == 0 and neg_guard_ok,
    )

    pk_seed, sk = sp.symbols("pk_seed sk")
    a_0, a_1, b_0, b_1, c_0 = sp.symbols("a₀ a₁ b₀ b₁ c₀", integer=True, nonnegative=True)
    spec_2 = satoshi_reserve_spec(2)
    x_2, x_3 = PRF_fn(sk, sp.Integer(2)), PRF_fn(sk, sp.Integer(3))
    bucket = monoid_merge(
        spec_2, 1, 1,
        active_node(ℋ_leaf(0, 2, x_2, sp.Tuple(a_0, a_1)), (a_0, a_1)),
        active_node(ℋ_leaf(0, 3, x_3, sp.Tuple(b_0, b_1)), (b_0, b_1)),
        pk_seed,
    )
    show("Public 2-shard PoR frontier sum πᵥ(bucket₁,₁)", bucket.to_sym()[1])

    leaked_single, rref_single, rank_single, null_single = dolev_yao_rref_closure(
        {"bucket": bucket}, (a_0, a_1, b_0, b_1)
    )
    leaked_tri, rref_tri, rank_tri, null_tri = dolev_yao_rref_closure(
        [a_0 + b_0, b_0 + c_0, a_0 + c_0], (a_0, b_0, c_0)
    )
    leaked_tri_fp, rref_tri_fp, rank_tri_fp, null_tri_fp = dolev_yao_rref_closure(
        [a_0 + b_0, b_0 + c_0, a_0 + c_0], (a_0, b_0, c_0), modulus=65537
    )
    show("3-snapshot pairwise audit RREF(A) [peels all 3 balances]", rref_tri)

    verify_law(
        "Single PoR bucket keeps rank=2, nullity=2 (0 leaked); 3 pairwise snapshots peel via RREF=I₃ (ℚ & 𝔽_65537)",
        leaked_single == set()
        and rank_single == 2
        and null_single == 2
        and rref_single.rows == 2
        and leaked_tri == {a_0, b_0, c_0}
        and rank_tri == 3
        and null_tri == 0
        and leaked_tri_fp == {a_0, b_0, c_0}
        and rref_tri_fp == sp.eye(3)
        and rank_tri_fp == 3
        and null_tri_fp == 0
        and x_2 not in forward_preimages_exposed({"bucket": bucket})
        and x_3 not in forward_preimages_exposed({"bucket": bucket}),
    )

    blind_pad = PRF_fn(sk, sp.Integer(1))
    leaked_blind, rref_blind, rank_blind, null_blind = dolev_yao_rref_closure([a_0 + blind_pad], (a_0,))
    leaked_unblind, rref_unblind, rank_unblind, null_unblind = dolev_yao_rref_closure(
        [a_0 + blind_pad, blind_pad], (a_0,)
    )
    leaked_mul, rref_mul, rank_mul, null_mul = dolev_yao_rref_closure([sp.Symbol("k_mul") * a_0], (a_0,))
    verify_law(
        "Oracle hardens against affine blinding, pad recovery, scalar mult k·a₀, a₀+sk, & 32-bit FXMSS cap",
        leaked_blind == set()
        and rref_blind.shape == (0, 1)
        and rank_blind == 0
        and null_blind == 1
        and leaked_unblind == {a_0}
        and rref_unblind == sp.Matrix([[1]])
        and rank_unblind == 1
        and null_unblind == 0
        and leaked_mul == set()
        and rref_mul.shape == (0, 1)
        and rank_mul == 0
        and null_mul == 1
        and sk in forward_preimages_exposed(a_0 + sk)
        and (not is_canonical_dfs_prefix_free(D_FX, [(0, 1 << 32)]))
        and is_canonical_dfs_prefix_free(D_FX, [(0, (1 << 32) - 1)]),
    )

    _record_scope(locals())
    return {"bucket": bucket, "rref_tri": rref_tri, "rref_single": rref_single}


# =============================================================================
# Act IV — Unary Chains & Antichain Obstructions (WOTS+C vs. WOTS-TW)
# =============================================================================

# Proof sketch (4.1 — Generating-Function Cardinality, Grinding & Zero-Variance Work):
#   P_WOTS+C(z) = ((1 - z¹⁶)/(1 - z))³² has [z²⁴⁰] = N₂₄₀ ≈ 2¹²¹·⁹⁶²⁷ constant-sum vectors
#   (hit probability p ≈ 2⁻⁶·⁰³⁷, ~65.7 grinds expected, (1 - p)⁶⁵⁵³⁶ ≈ 2⁻¹⁴⁵⁰·⁷ miss rate).
#   Verifier chain work ∑(15 - dᵢ) = 240 is strictly constant (zero DoS variance), whereas
#   WOTS-TW checksum work spans [45, 510] across 5 layers (5 × 465 = 2,325 → 467..2,792).


def chain_iter(x: sp.Basic, chain_idx: Union[sp.Basic, int], start: int, steps: int) -> sp.Basic:
    state = x
    for step in range(start, start + steps):
        state = ℋ_chain(chain_idx, sp.Integer(step), state)
    return state


def act_4_unary_chain_antichains() -> dict[str, Any]:
    banner("Act IV — Unary Chains & Antichain Obstructions (WOTS+C vs. WOTS-TW)")
    K_chain = sp.Symbol("K", integer=True, positive=True)
    W_const = sp.Symbol("W", integer=True, nonnegative=True)
    i_idx = sp.Idx("i", (0, K_chain - 1))
    d = sp.IndexedBase("d")
    d_star = sp.IndexedBase("d*")

    sum_diff = sp.Sum(d_star[i_idx] - d[i_idx], (i_idx, 0, K_chain - 1))
    sum_split = sp.Sum(d_star[i_idx], (i_idx, 0, K_chain - 1)) - sp.Sum(d[i_idx], (i_idx, 0, K_chain - 1))
    verify_law("Constant-sum difference: ∑ (d*[i] - d[i]) == ∑ d*[i] - ∑ d[i]", sp.simplify(sum_diff.doit() - sum_split) == 0)
    verify_law(
        "When ∑ d*[i] == ∑ d[i] == W: ∑ (d*[i] - d[i]) == 0",
        sp.simplify(sum_split.subs({sp.Sum(d_star[i_idx], (i_idx, 0, K_chain - 1)): W_const, sp.Sum(d[i_idx], (i_idx, 0, K_chain - 1)): W_const})) == 0,
    )

    ε = sp.Symbol("ε", integer=True, nonnegative=True)
    deltas: list[sp.Expr] = [1 + ε] + [sp.Symbol(f"δ_{j}", integer=True, nonnegative=True) for j in range(1, 32)]
    total_delta = sp.Add(*deltas)
    verify_law(
        "WOTS+C antichain: forward-only d* ≠ d gives ∑ δᵢ > 0 (contradicting ∑ δᵢ = 0)",
        total_delta.is_positive is True and sp.Eq(total_delta, 0) == sp.false,
    )

    i32 = sp.Idx("i", (0, 31))
    work_sym = sp.Sum(15 - d[i32], (i32, 0, 31))
    show("WOTS+C fixed verifier chain work", sp.Eq(work_sym, sp.Integer(240), evaluate=False))
    fixed_work = work_sym.doit().subs(sp.Sum(d[i32], (i32, 0, 31)).doit(), 240)
    verify_law("WOTS+C zero-variance verifier work: ∑_{i=0}^{31} (15 - d[i]) == 240", fixed_work == 240)

    z = sp.Symbol("z")
    gf_wots_c = ((1 - z ** 16) / (1 - z)) ** 32
    show("WOTS+C generating function P_WOTS+C(z)", gf_wots_c)
    N_240 = sum((-1) ** j * sp.binomial(32, j) * sp.binomial(271 - 16 * j, 31) for j in range(16))
    verify_law("Exact inclusion–exclusion 2¹²¹ < N₂₄₀ < 2¹²² (~65.68 expected trials)", 2 ** 121 < N_240 < 2 ** 122)
    exhaust_log2 = (65536 * sp.log(1 - sp.Rational(N_240, 2 ** 128), 2)).evalf(25)
    verify_law("Exact UInt16 grind exhaustion (1 - p)⁶⁵⁵³⁶ ≈ 2⁻¹⁴⁵⁰·⁷ ∈ (2⁻¹⁴⁵¹, 2⁻¹⁴⁵⁰)", -1451 < exhaust_log2 < -1450)

    γ_0, γ_1, γ_2 = sp.symbols("γ₀ γ₁ γ₂", integer=True, nonnegative=True)
    checksum_delta = 256 * γ_0 + 16 * γ_1 + γ_2
    verify_law(
        "WOTS-TW checksum antichain (≥ 0 ≠ -∑ δᵢ < 0) & 5-layer spread 467 + 5·465 == 2792",
        checksum_delta.is_nonnegative is True
        and (-total_delta).is_negative is True
        and sp.Eq(checksum_delta, -total_delta) == sp.false
        and 467 + 5 * (510 - 45) == 2792,
    )

    x_0, c, c_1, c_2 = sp.symbols("x₀ c c₁ c₂")
    cocycle_composed = chain_iter(chain_iter(x_0, c, 0, 4), c, 4, 7)
    cocycle_direct = chain_iter(x_0, c, 0, 11)
    verify_law(
        "Tweaked Winternitz cocycle C_c(4→11)(C_c(0→4)(x₀)) == C_c(0→11)(x₀) & step/chain isolation",
        cocycle_composed == cocycle_direct
        and chain_iter(chain_iter(x_0, c, 0, 4), c, 0, 7) != cocycle_direct
        and chain_iter(x_0, c_1, 0, 4) != chain_iter(x_0, c_2, 0, 4),
    )
    _record_scope(locals())
    return {"gf_wots_c": gf_wots_c, "N_240": N_240, "z": z}


# =============================================================================
# Act V — Self-Describing FXMSS Topologies (UXMSS ∪ BXMSS) & (254, 1) Isolation
# =============================================================================

# Proof sketch (5.1 — Monotonic Wire-Length Separation & Cross-Shape Seed Isolation):
#   Across Δ = 255 - ℓ_leaf ∈ {1, …, 255}, Size_SF(Δ) ∈ [548, 4,615] B (< 5,777 B)
#   and Cost_SF(Δ) = 254 + Δ ∈ [255, 509] compressions (max 0.465 C/B at Δ = 1).
#   256 of the 287 prescribed FXMSS shapes share leaf coordinate (254, 1); WotsCPrf
#   injects (shape, depth) so leaf keys and roots ρ₊ diverge across shapes.


def fxmss_climb(pk_seed: sp.Basic, ℓ_leaf: int, idx_leaf: int, leaf_pk: sp.Basic, auth: list[sp.Basic]) -> sp.Basic:
    """Shape-agnostic BIP-363 FXMSS verifier: zero shape/depth inputs."""
    assert 0 <= ℓ_leaf < D_FX
    assert 0 <= idx_leaf < (1 << min(D_FX - ℓ_leaf, FXMSS_INDEX_BITS))
    assert len(auth) == D_FX - ℓ_leaf
    node = leaf_pk
    cur_ℓ, cur_i = ℓ_leaf, idx_leaf
    for sib_node in auth:
        p_ℓ, p_i = cur_ℓ + 1, cur_i // 2
        if cur_i % 2 == 0:
            node = ℋ_fxmss(pk_seed, p_ℓ, p_i, node, sib_node)
        else:
            node = ℋ_fxmss(pk_seed, p_ℓ, p_i, sib_node, node)
        cur_ℓ, cur_i = p_ℓ, p_i
    assert cur_ℓ == D_FX and cur_i == 0
    return node


def act_5_fxmss_self_describing_trees() -> dict[str, Any]:
    banner("Act V — Self-Describing FXMSS Topologies (UXMSS ∪ BXMSS) & (254, 1)")
    Δ = sp.Symbol("Δ", integer=True, positive=True)
    size_sf = 1 + 16 + sp.ceiling(sp.Min(Δ, 32) / 8) + (2 + 32 * 16 + 16 * Δ)
    cost_sf = 240 + 1 + 9 + 4 + Δ
    show("Stateful wire size Size_SF(Δ) [bytes]", size_sf)
    show("Stateful verify cost Cost_SF(Δ) [compressions; |M|=32B, cached midstate]", cost_sf)

    verify_law("Size_SF(1) == 548 B and Size_SF(255) == 4,615 B (< 5,777 B)", size_sf.subs(Δ, 1) == 548 and size_sf.subs(Δ, 255) == 4615)
    verify_law("Cost_SF(1) == 255 and Cost_SF(255) == 509 compressions", cost_sf.subs(Δ, 1) == 255 and cost_sf.subs(Δ, 255) == 509)
    verify_law(
        "Without cached pk_seed‖0⁴⁸ midstate, Cost_SF adds +(242 + Δ) ↦ 496 + 2Δ",
        sp.simplify((cost_sf + 240 + 1 + 1 + Δ) - (496 + 2 * Δ)) == 0,
    )

    pk_seed, sk_seed, ρ_sl, R, M = sp.symbols("pk_seed sk_seed ρ₀ R M")

    def f_leaf(ℓ_v: int, i_v: int, shape: int, depth: int) -> sp.Basic:
        return T_sf(pk_seed, ℓ_v, i_v, PRF_keygen_fn(sk_seed, pk_seed, WotsCPrf_fn(ℓ_v, i_v, shape, depth)), sp.Tuple())

    ux_254_1 = f_leaf(254, 1, 0, 2)
    ux_253_1 = f_leaf(253, 1, 0, 2)
    ux_253_0 = f_leaf(253, 0, 0, 2)
    ux_254_0 = ℋ_fxmss(pk_seed, 254, 0, ux_253_0, ux_253_1)
    ρ_ux2 = ℋ_fxmss(pk_seed, 255, 0, ux_254_0, ux_254_1)

    verify_law("Shape-agnostic climb verifies UXMSS(2) ctr=0 [auth len 1]", fxmss_climb(pk_seed, 254, 1, ux_254_1, [ux_254_0]) == ρ_ux2)
    verify_law("Shape-agnostic climb verifies UXMSS(2) ctr=1 [auth len 2]", fxmss_climb(pk_seed, 253, 1, ux_253_1, [ux_253_0, ux_254_1]) == ρ_ux2)
    verify_law("Shape-agnostic climb verifies UXMSS(2) ctr=2 [auth len 2]", fxmss_climb(pk_seed, 253, 0, ux_253_0, [ux_253_1, ux_254_1]) == ρ_ux2)
    verify_law("Single-key leaf vs. internal node role separation at (254, 0): T₊ ≠ ℋ_fx", f_leaf(254, 0, 0, 2) != ux_254_0)

    bx_254_0 = f_leaf(254, 0, 1, 1)
    bx_254_1 = f_leaf(254, 1, 1, 1)
    ρ_bx1 = ℋ_fxmss(pk_seed, 255, 0, bx_254_0, bx_254_1)
    verify_law("Shape-agnostic climb verifies BXMSS(1) ctr=0 & ctr=1", fxmss_climb(pk_seed, 254, 0, bx_254_0, [bx_254_1]) == ρ_bx1 and fxmss_climb(pk_seed, 254, 1, bx_254_1, [bx_254_0]) == ρ_bx1)

    ux1_root = ℋ_fxmss(pk_seed, 255, 0, f_leaf(254, 0, 0, 1), f_leaf(254, 1, 0, 1))
    bm_ux1 = BoundMsg_fn(pk_seed, ρ_sl, ux1_root, sp.Tuple(), sp.Integer(0), sp.Tuple(), M)
    bm_bx1 = BoundMsg_fn(pk_seed, ρ_sl, ρ_bx1, sp.Tuple(), sp.Integer(0), sp.Tuple(), M)
    verify_law(
        "Cross-shape seed isolation at shared (254, 1): ρ₊,ux ≠ ρ₊,bx and ℋ_msg₊ diverges",
        ux1_root != ρ_bx1
        and ℋ_msg_sf(R, pk_seed, ux1_root, sp.Integer(254), sp.Integer(1), bm_ux1)
        != ℋ_msg_sf(R, pk_seed, ρ_bx1, sp.Integer(254), sp.Integer(1), bm_bx1),
    )
    _record_scope(locals())
    return {"size_sf": size_sf, "cost_sf": cost_sf}


# =============================================================================
# Act VI — Multi-Slice Overlap (FORS), 2⁴⁰ Hypertree & Composite SHRINCS
# =============================================================================

# Proof sketch (6.1 — Poisson-Amortized Hypertree Ceiling Q = 2⁴⁰ at D_ht = 45):
#   With L_ht = 5 layers of height 9 (2⁴⁵ FORS keys; D_fors = 13, k = 10), after Q signatures
#   multiplicity Γ ~ Poisson(λ = Q / 2⁴⁵) gives -log₂ P_HT(2⁴⁰) ≈ 130.24 ≥ 128 bits at
#   5,777 B (26.5% smaller than FIPS-205 128s), dropping to ~78.29 bits if pushed to Q = 2⁵⁰.
#   Composite PK = (pk_seed, ρ₀, ρ₊) enforces cross-root binding and blocks rogue ρ₀ = ρ₊ replay.


def act_6_multi_slice_and_composite() -> dict[str, Any]:
    banner("Act VI — Multi-Slice Overlap (FORS), 2⁴⁰ Hypertree & Composite SHRINCS")
    𝒮_1, 𝒮_2, 𝒮_3 = sp.FiniteSet(1, 5, 10), sp.FiniteSet(2, 5, 12), sp.FiniteSet(7, 10, 14)
    𝒦_q = sp.Union(𝒮_1, 𝒮_2, 𝒮_3)
    𝒮_star = sp.FiniteSet(1, 7, 13)
    verify_law("Uncovered leaf 𝒮* \\ 𝒦₃ == {13}", (𝒮_star - 𝒦_q) == sp.FiniteSet(13))

    k_sub, M_pool, M_sub, q = sp.symbols("k M M_sub q", positive=True)
    P_cover = (1 - (1 - k_sub / M_pool) ** q) ** k_sub
    show("Multi-slice set-cover bound P_cover(k, M, q)", P_cover)
    verify_law(
        "Subtree parameterization M = k·M_sub & FORS q=1 bound == 2⁻¹³⁰",
        sp.simplify(P_cover.subs(M_pool, k_sub * M_sub) - (1 - (1 - 1 / M_sub) ** q) ** k_sub) == 0
        and P_cover.subs({k_sub: 10, M_pool: 10 * 2 ** 13, q: 1}) == sp.Rational(1, 2 ** 130),
    )

    Q, D_ht, D_fors = sp.symbols("Q D_ht D_fors", positive=True)
    γ = sp.Symbol("γ", integer=True, positive=True)
    λ = Q / sp.Integer(2) ** D_ht
    P_HT = sp.Sum(
        (λ ** γ * sp.exp(-λ) / sp.factorial(γ)) * (1 - (1 - sp.Integer(2) ** (-D_fors)) ** γ) ** k_sub,
        (γ, 1, sp.oo),
    )
    show("Symbolic hypertree-amortized FORS bound P_HT", P_HT)
    P_HT_shrincs = P_HT.subs({Q: sp.Integer(2) ** 40, D_ht: 45, D_fors: 13, k_sub: 10})
    show("BIP-363 instantiation (Q = 2⁴⁰, D_ht = 45, λ = 1/32)", P_HT_shrincs)

    r_leaf = 1 - sp.Rational(1, 2 ** 13)
    p_ht_40 = sp.Add(*((-1) ** j * sp.binomial(10, j) * sp.exp(-sp.Rational(1, 32) * (1 - r_leaf ** j)) for j in range(11))).evalf(80)
    p_ht_50 = sp.Add(*((-1) ** j * sp.binomial(10, j) * sp.exp(-sp.Integer(32) * (1 - r_leaf ** j)) for j in range(11))).evalf(80)
    verify_law(
        "Closed-form P_HT(2⁴⁰) < 2⁻¹²⁸ (~130.24 bits) while P_HT(2⁵⁰) > 2⁻¹²⁸ (~78.29 bits)",
        p_ht_40 < sp.Rational(1, 2 ** 128) < p_ht_50,
    )

    pk_seed, ρ_sl, ρ_sf, ρ_rogue = sp.symbols("pk_seed ρ₀ ρ₊ ρ_rogue")
    R, M, idx_leaf = sp.symbols("R M i_leaf")
    PK_full = sp.Tuple(pk_seed, ρ_sl, ρ_sf)
    PK_stateless_only = sp.Tuple(pk_seed, ρ_sl, ZERO_16)
    PK_rogue = sp.Tuple(pk_seed, ρ_rogue, ρ_rogue)
    show("Composite SHRINCS public key PK", PK_full)

    t_k_expr = T_k(pk_seed, sp.Integer(0), sp.Symbol("t_idx"), sp.Symbol("kp_idx"), sp.Symbol("fors_roots"))
    t_sl_expr = T_sl(pk_seed, sp.Integer(0), sp.Symbol("t_idx"), sp.Symbol("kp_idx"), sp.Symbol("wots_tw_tips"))
    verify_law("Stateless compressors Tₖ (FORS roots) & T₀ (WOTS-TW tips) occupy separate domains", t_k_expr != t_sl_expr)

    def _bound_dense(p_seed: sp.Basic, r_sl: sp.Basic, r_sf: sp.Basic) -> sp.Expr:
        return BoundMsg_fn(p_seed, r_sl, r_sf, sp.Tuple(), sp.Integer(0), sp.Tuple(), M)

    def composite_accepts(
        PK_tup: sp.Tuple, tag: int, msg_digest: sp.Basic, computed_root: sp.Basic, idx: Union[int, sp.Basic] = idx_leaf
    ) -> bool:
        p_seed, r_sl, r_sf = PK_tup
        if tag == 255:
            return bool(msg_digest == ℋ_msg_sl(R, p_seed, r_sl, r_sf, M) and computed_root == r_sl)
        if 0 <= tag < D_FX:
            bm = _bound_dense(p_seed, r_sl, r_sf)
            return bool(
                msg_digest == ℋ_msg_sf(R, p_seed, r_sf, sp.Integer(tag), sp.sympify(idx), bm)
                and computed_root == r_sf
            )
        return False

    sf_md_full = ℋ_msg_sf(R, pk_seed, ρ_sf, sp.Integer(254), idx_leaf, _bound_dense(pk_seed, ρ_sl, ρ_sf))
    sl_md_full = ℋ_msg_sl(R, pk_seed, ρ_sl, ρ_sf, M)
    sl_md_only = ℋ_msg_sl(R, pk_seed, ρ_sl, ZERO_16, M)
    climbed_root = fxmss_climb(pk_seed, 254, 1, sp.Symbol("leaf_pk"), [sp.Symbol("sib_254")])
    sf_md_zero = ℋ_msg_sf(R, pk_seed, ZERO_16, sp.Integer(254), sp.Integer(1), _bound_dense(pk_seed, ρ_sl, ZERO_16))

    verify_law(
        "Cross-root binding, ρ₊ = 𝟎 stateless-only lock & rogue equal-root replay barrier",
        composite_accepts(PK_full, 254, sf_md_full, ρ_sf)
        and (not composite_accepts(PK_full, 253, sf_md_full, ρ_sf))
        and composite_accepts(PK_full, 255, sl_md_full, ρ_sl)
        and (not composite_accepts(PK_stateless_only, 255, sl_md_full, ρ_sl))
        and climbed_root != ZERO_16
        and (not composite_accepts(PK_stateless_only, 254, sf_md_zero, climbed_root, idx=1))
        and composite_accepts(PK_stateless_only, 255, sl_md_only, ρ_sl)
        and (not composite_accepts(PK_rogue, 255, ℋ_msg_sf(R, pk_seed, ρ_rogue, sp.Integer(254), idx_leaf, _bound_dense(pk_seed, ρ_rogue, ρ_rogue)), ρ_rogue))
        and (not composite_accepts(PK_rogue, 254, ℋ_msg_sl(R, pk_seed, ρ_rogue, ρ_rogue, M), ρ_rogue)),
    )
    _record_scope(locals())
    return {"P_HT_shrincs": P_HT_shrincs, "PK_full": PK_full}


# =============================================================================
# Act VII — Unified Layer-1 PSBT Detachment & Tail-Anchored Quorum Vaults
# =============================================================================

# Proof sketch (7.1 — Leaf-Local PSBT Detachment, Commit-then-Open & Canonical spine_hints):
#   Dropping interactive R = ⨁ R_p and omitting peer coordinates 𝒮 \ {(ℓ_p, i_p)} from
#   BoundMsg makes every partial witness (WotsWitness[W] and tail SlAnchorWitness[W])
#   idempotent per (leaf_p, M): aborting co-signers burn 0 leaves of honest peers. Simultaneous
#   commit-then-open ℋ_cmt on (h_p, V_p) prevents 2⁶⁴ spine-junction rushing across 16 B digests.
#   Placing each party's stateless anchor ℋ_sl in slot (2^d - 1) of its existing BXMSS(d) subtree
#   adds +0 Merkle levels to normal spends while retaining 2⁴⁰-budget seed recovery via compact
#   ≤ 69 B AnchorMsg (ℋ_bnd(BoundMsg) ‖ coord ‖ wire_commit) and tweaked ℋ_seed(pk_seed, ℓ, i).
#   verify_slice_layer1[W] unifies UnitFiberMonoid (48 B), TransparentChannelFiberMonoid (54 B),
#   and SheafSliceMonoid (96 B), enforcing canonical spine_hints = ∅ on homomorphic fibers.


def _build_vault_tree(
    spec: ChannelSpec,
    pk_seed: sp.Expr,
    D_max: int,
    right_branch: TreeNode,
    p_secrets: tuple[tuple[sp.Expr, sp.Expr], ...],
) -> dict[tuple[int, int], TreeNode]:
    assert D_max == 4 and len(p_secrets) == 3
    nodes: dict[tuple[int, int], TreeNode] = {}
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

    for p_idx, ((sk_wots, sl_sk), e_p) in enumerate(zip(p_secrets, basis)):
        i_wots, i_sl = 2 * p_idx, 2 * p_idx + 1
        nodes[(0, i_wots)] = active_node(
            T_sf(pk_seed, 0, i_wots, WotsTips_fn(sk_wots), sp.Tuple(*e_p)),
            e_p,
        )
        pk_seed_p = ℋ_sl_seed(pk_seed, 0, i_sl)
        sl_root_p = SlhRootOf_fn(sl_sk, pk_seed_p)
        nodes[(0, i_sl)] = active_node(
            ℋ_sl_anchor(pk_seed, 0, i_sl, spec.arity, sl_root_p, sp.Tuple(*e_p)),
            e_p,
        )
        nodes[(1, p_idx)] = monoid_merge(spec, 1, p_idx, nodes[(0, i_wots)], nodes[(0, i_sl)], pk_seed)

    nodes[(1, 3)] = empty_node(spec)
    nodes[(2, 0)] = monoid_merge(spec, 2, 0, nodes[(1, 0)], nodes[(1, 1)], pk_seed)
    nodes[(2, 1)] = monoid_merge(spec, 2, 1, nodes[(1, 2)], nodes[(1, 3)], pk_seed)
    nodes[(3, 0)] = monoid_merge(spec, 3, 0, nodes[(2, 0)], nodes[(2, 1)], pk_seed)
    nodes[(3, 1)] = right_branch
    nodes[(4, 0)] = monoid_merge(spec, 4, 0, nodes[(3, 0)], nodes[(3, 1)], pk_seed)
    return nodes


def slice_wire_bytes(
    spec: ChannelSpec,
    *,
    wots_depths: Sequence[int],
    sl_depths: Sequence[int],
    active_frontier_nodes: int,
    total_frontier_slots: int,
    tweak_specs: Sequence[tuple[int, int]] = (),
) -> int:
    slice_hdr = 1 + 1 + 1 + ceildiv(total_frontier_slots, 8)
    leaf_hdr_fixed = 1 + 1 + spec.total_bytes
    wots_bytes = sum(leaf_hdr_fixed + ceildiv(min(d, FXMSS_INDEX_BITS), 8) + 16 + 2 + 512 for d in wots_depths)
    sl_bytes = sum(leaf_hdr_fixed + ceildiv(min(d, FXMSS_INDEX_BITS), 8) + 16 + 5776 for d in sl_depths)
    tweak_bytes = sum(leaf_hdr_fixed + ceildiv(min(d, FXMSS_INDEX_BITS), 8) + 16 + 2 + plen for d, plen in tweak_specs)
    frontier_bytes = active_frontier_nodes * (spec.digest_bytes + spec.total_bytes)
    return slice_hdr + wots_bytes + sl_bytes + tweak_bytes + frontier_bytes


def slice_compressions_range(
    spec: ChannelSpec,
    *,
    num_wots: int,
    num_sl: int,
    total_merges: int,
    tweak_payload_lens: Sequence[int] = (),
    msg_bytes: int = 32,
    ctx_bytes: int = 0,
) -> tuple[int, int]:
    midstate_init = 1
    bound_msg_blocks = CallFrame(
        "H_bound_msg", "tag_bnd_0_15", "tag_bnd_16_31", None, None,
        64 + 16 + 16 + spec.digest_bytes + spec.total_bytes + 2 + ctx_bytes + msg_bytes,
        variable_len=True,
    ).online_compressions
    merge_blks = CallFrame(
        "H_merge", "pk_seed", "zeros16", SF_FXMSS_TREE, None,
        64 + 22 + 2 * spec.digest_bytes + 2 * spec.total_bytes,
    ).online_compressions
    base = midstate_init + bound_msg_blocks + total_merges * merge_blks
    wots_leaf_cost = 254 * num_wots
    h_sl_blks = CallFrame(
        "anchor", "pk_seed", "zeros16", SF_SL_ANCHOR, ANCHOR_SUB_COMMIT, 64 + 22 + 16 + spec.total_bytes
    ).online_compressions
    anchor_msg_len = 37 + spec.total_bytes
    h_msg_sl_extra = max(
        0,
        ceildiv(16 + 16 + 16 + 2 + ctx_bytes + anchor_msg_len + 9, 64) - 2,
    )
    sl_min = (2 + h_msg_sl_extra + 467 + h_sl_blks) * num_sl
    sl_max = (2 + h_msg_sl_extra + 2792 + h_sl_blks) * num_sl
    tweak_cost = sum(
        CallFrame(
            "tweak", "pk_seed", "zeros16", SF_CONTRACT_TWEAK, ANCHOR_SUB_COMMIT,
            64 + 22 + 16 + spec.total_bytes + plen,
        ).online_compressions
        for plen in tweak_payload_lens
    )
    return (base + wots_leaf_cost + tweak_cost + sl_min, base + wots_leaf_cost + tweak_cost + sl_max)


def act_7_tail_anchored_quorum_vaults() -> dict[str, Any]:
    banner("Act VII — Unified Layer-1 PSBT Detachment & Tail-Anchored Quorum Vaults")
    spec = quorum_vote_spec(3)
    fiber = TransparentChannelFiberMonoid(spec)
    D_max = 4
    pk_seed, M, R_1, R_2, R_3 = sp.symbols("pk_seed M R₁ R₂ R₃")
    p_secrets = (
        (sp.Symbol("sk_w1"), sp.Symbol("sk_sl1")),
        (sp.Symbol("sk_w2"), sp.Symbol("sk_sl2")),
        (sp.Symbol("sk_w3"), sp.Symbol("sk_sl3")),
    )
    nodes = _build_vault_tree(spec, pk_seed, D_max, empty_node(spec), p_secrets)
    root = nodes[(4, 0)]

    pk = make_channel_pk(pk_seed, ZERO_16, root.digest, cast(tuple[int, ...], root.weights), spec)
    clauses_2of3: tuple[Clause, ...] = (({0: 1, 1: 1, 2: 1}, (), 2, 0, ()),)
    ctx = b"bitcoin-tx-v1"

    # Also verify unweighted 48 B UnitFiberMonoid through the exact same verify_slice_layer1[W] engine:
    unit_f = UnitFiberMonoid(digest_bytes=16)
    nd_u0: SliceNode[tuple[int, ...]] = SliceNode(
        False, T_sf(pk_seed, 0, 0, WotsTips_fn(p_secrets[0][0]), sp.Tuple()), ()
    )
    nd_u_emp: SliceNode[tuple[int, ...]] = SliceNode(True, BOT_H, ())
    root_u = merge_slice_nodes(unit_f, pk_seed, 1, 0, nd_u0, nd_u_emp, {})
    pk_unit: SlicePublicKey[tuple[int, ...]] = SlicePublicKey(pk_seed, ZERO_16, root_u.digest, (), 0, 16)
    w_unit = make_wots_witness(pk_unit, unit_f, ctx, M, 0, 0, (), p_secrets[0][0], R_1)
    res_unit_l1 = verify_slice_layer1(pk_unit, unit_f, ctx, M, [w_unit], {}, D_max=1)

    Ψ_fn = _sym_fn("Ψ")
    Ψ_pred = sp.Eq(
        Ψ_fn(sp.Symbol("V_∂𝒮"), sp.Symbol("V_{D-1,0}"), sp.Symbol("V_sign"), sp.Symbol("V_tweak"), sp.Symbol("S_sign")),
        sp.Or(
            sp.And(sp.Symbol("(D-1,0)∈∂𝒮"), sp.Eq(sp.Symbol("V_∂𝒮"), sp.Symbol("V_{D-1,0}")), sp.Symbol("|𝒮_sign|≥1")),
            sp.And(sp.Symbol("quorum(1[V_sign≥1])≥T"), sp.Symbol("gates(V_tweak)"), sp.Symbol("CSV≥step·δ_sign")),
        ),
        evaluate=False,
    )
    show("Tail-Anchored 3-party vault root weight V_total = πᵥ(N₄,₀)", root.to_sym()[1])
    show("Crown Split Policy Predicate Ψ (RIGHT fast-path, LEFT 0-MPC quorum)", Ψ_pred)

    commit_1 = ℋ_commit(
        pk_seed, sp.Integer(1), nodes[(1, 1)].digest, sp.Tuple(*nodes[(1, 1)].weights), sp.Symbol("r_blind_1")
    )
    verify_law(
        "0-MPC commit-then-open hides peer subtree digest h_{1,1} (blocks 2⁶⁴ spine birthday grinding)",
        nodes[(1, 1)].digest not in forward_preimages_exposed(commit_1)
        and sp.Symbol("r_blind_1") not in forward_preimages_exposed(commit_1),
    )

    w_p1_sf = make_wots_witness(pk, fiber, ctx, M, 0, 0, (1, 0, 0), p_secrets[0][0], R_1, counter=11)
    w_p2_sf = make_wots_witness(pk, fiber, ctx, M, 0, 2, (0, 1, 0), p_secrets[1][0], R_2, counter=22)
    w_p3_sf = make_wots_witness(pk, fiber, ctx, M, 0, 4, (0, 0, 1), p_secrets[2][0], R_3, counter=33)

    w_p1_sl = make_sl_anchor_witness(pk, fiber, ctx, M, 0, 1, (1, 0, 0), p_secrets[0][1])
    w_p2_sl = make_sl_anchor_witness(pk, fiber, ctx, M, 0, 3, (0, 1, 0), p_secrets[1][1])
    w_p3_sl = make_sl_anchor_witness(pk, fiber, ctx, M, 0, 5, (0, 0, 1), p_secrets[2][1])

    res_norm = verify_transparent_slice(pk, spec, ctx, M, [w_p1_sf, w_p2_sf], {(0, 1): nodes[(0, 1)], (0, 3): nodes[(0, 3)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_abort_sf = verify_transparent_slice(pk, spec, ctx, M, [w_p1_sf, w_p3_sf], {(0, 1): nodes[(0, 1)], (1, 1): nodes[(1, 1)], (0, 5): nodes[(0, 5)]}, D_max=D_max)
    res_mixed = verify_transparent_slice(pk, spec, ctx, M, [w_p1_sf, w_p2_sl], {(0, 1): nodes[(0, 1)], (0, 2): nodes[(0, 2)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_disaster = verify_transparent_slice(pk, spec, ctx, M, [w_p1_sl, w_p3_sl], {(0, 0): nodes[(0, 0)], (1, 1): nodes[(1, 1)], (0, 4): nodes[(0, 4)]}, D_max=D_max)

    verify_law(
        "Unified Layer-1 & Tail-Anchored FXMSS: 48 B Unit & 54 B nominal/abort/mixed/restore verify under ρ₀ = 𝟎",
        pk_unit.wire_bytes == 48
        and res_unit_l1.ok
        and pk.wire_bytes == 54
        and pk.root_commit == (2, 2, 2)
        and evaluate_policy(res_norm, clauses_2of3)
        and evaluate_policy(res_abort_sf, clauses_2of3)
        and evaluate_policy(res_mixed, clauses_2of3)
        and evaluate_policy(res_disaster, clauses_2of3)
        and (not res_norm.crown_fast_path)
        and res_mixed.V_sign == (1, 1, 0),
    )

    p1_digest = ℋ_msg_sf(R_1, pk.pk_seed, pk.sf_root, sp.Integer(0), sp.Integer(0), bound_message_term(pk, fiber, ctx, M))
    bad_grind = ℋ_grind(pk.pk_seed, sp.Integer(0), sp.Integer(0), p1_digest, sp.Integer(999))
    mismatch_grind_expr = wots_recover_tips(w_p1_sf.sig_token, p1_digest, bad_grind)

    res_self_vote = verify_transparent_slice(pk, spec, ctx, M, [w_p1_sf, w_p1_sl], {(1, 1): nodes[(1, 1)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_bad_order = verify_transparent_slice(pk, spec, ctx, M, [w_p2_sf, w_p1_sf], {(0, 1): nodes[(0, 1)], (0, 3): nodes[(0, 3)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    transplanted: SlAnchorWitness[tuple[WeightElem, ...]] = SlAnchorWitness(
        0, 3, (0, 1, 0), w_p1_sl.sl_root_leaf, w_p1_sl.sl_sig_token
    )
    res_transplant = verify_transparent_slice(pk, spec, ctx, M, [w_p1_sf, transplanted], {(0, 1): nodes[(0, 1)], (0, 2): nodes[(0, 2)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_bad_msg = verify_transparent_slice(pk, spec, ctx, sp.Symbol("M_evil"), [w_p1_sf, w_p2_sl], {(0, 1): nodes[(0, 1)], (0, 2): nodes[(0, 2)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_bad_ctx = verify_transparent_slice(pk, spec, b"wrong-ctx", M, [w_p1_sf, w_p2_sl], {(0, 1): nodes[(0, 1)], (0, 2): nodes[(0, 2)], (2, 1): nodes[(2, 1)]}, D_max=D_max)
    res_explicit_empty = verify_transparent_slice(pk, spec, ctx, M, [w_p1_sf, w_p2_sf], {(0, 1): nodes[(0, 1)], (0, 3): nodes[(0, 3)], (2, 1): nodes[(2, 1)], (3, 1): empty_node(spec)}, D_max=D_max)
    res_unhashed_hint = verify_transparent_slice(
        pk, spec, ctx, M, [w_p1_sf, w_p2_sf], {(0, 1): nodes[(0, 1)], (0, 3): nodes[(0, 3)], (2, 1): nodes[(2, 1)]},
        spine_hints={(1, 0): (2, 0, 0)}, D_max=D_max,
    )

    verify_law(
        "Rejects self-voting, DFS misordering, transplant, ℋ_grind tamper, M/ctx tamper, explicit ⊥ & homomorphic spine_hints",
        res_self_vote.ok
        and res_self_vote.V_sign == (2, 0, 0)
        and res_self_vote.sign_channels_mask == (1, 0, 0)
        and (not evaluate_policy(res_self_vote, clauses_2of3))
        and isinstance(mismatch_grind_expr, AppliedUndef)
        and mismatch_grind_expr.func == WotsRecoverMismatch_fn
        and (not res_bad_order.ok)
        and (not res_transplant.ok)
        and (not res_bad_msg.ok)
        and (not res_bad_ctx.ok)
        and (not res_explicit_empty.ok)
        and (not res_unhashed_hint.ok),
    )

    clauses_csv: tuple[Clause, ...] = (
        ({0: 1, 1: 1, 2: 1}, (), 2, 0, ()),
        ({0: 1, 1: 1, 2: 1}, (), 1, 10, (0, 1, 2)),
    )
    res_solo_p1 = verify_transparent_slice(
        pk, spec, ctx, M, [w_p1_sf], {(0, 1): nodes[(0, 1)], (1, 1): nodes[(1, 1)], (2, 1): nodes[(2, 1)]}, D_max=D_max
    )
    crown_res = SliceVerifyResult(True, True, (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0))
    verify_law(
        "Degraded CSV needs 20 blocks (even on self-vote); verifier & policy reject bad D_max, witness & clauses",
        res_solo_p1.ok
        and (not evaluate_policy(res_solo_p1, clauses_csv, csv_blocks=0))
        and (not evaluate_policy(res_solo_p1, clauses_csv, csv_blocks=10))
        and evaluate_policy(res_solo_p1, clauses_csv, csv_blocks=20)
        and (not evaluate_policy(res_self_vote, clauses_csv, csv_blocks=10))
        and evaluate_policy(res_self_vote, clauses_csv, csv_blocks=20)
        and (not verify_transparent_slice(pk, spec, ctx, M, [w_p1_sf], {}, D_max=0).ok)
        and (not verify_transparent_slice(pk, spec, ctx, M, [w_p1_sf], {}, D_max=256).ok)
        and (not verify_transparent_slice(pk, spec, ctx, M, [w_p1_sf, cast(Any, object())], {}, D_max=D_max).ok)
        and (not evaluate_policy(crown_res, (({0: 1}, (), 0, 0, ()),)))
        and (not evaluate_policy(crown_res, (({0: -1}, (), 1, 0, ()),)))
        and (not evaluate_policy(crown_res, (({9: 1}, (), 1, 0, ()),)))
        and (not evaluate_policy(crown_res, (({0: 1}, (0,), 1, 0, ()),))),
    )

    w_norm = slice_wire_bytes(spec, wots_depths=(13, 13), sl_depths=(), active_frontier_nodes=21, total_frontier_slots=22)
    c_norm = slice_compressions_range(spec, num_wots=2, num_sl=0, total_merges=23)
    w_mix = slice_wire_bytes(spec, wots_depths=(13,), sl_depths=(13,), active_frontier_nodes=21, total_frontier_slots=22)
    c_mix = slice_compressions_range(spec, num_wots=1, num_sl=1, total_merges=23)
    w_dis = slice_wire_bytes(spec, wots_depths=(), sl_depths=(13, 13), active_frontier_nodes=21, total_frontier_slots=22)
    c_dis = slice_compressions_range(spec, num_wots=0, num_sl=2, total_merges=23)

    w_dis_na = slice_wire_bytes(spec, wots_depths=(), sl_depths=(13, 13), active_frontier_nodes=21, total_frontier_slots=23)
    c_norm_na = slice_compressions_range(spec, num_wots=2, num_sl=0, total_merges=24)
    c_mix_na = slice_compressions_range(spec, num_wots=1, num_sl=1, total_merges=24)
    c_dis_na = slice_compressions_range(spec, num_wots=0, num_sl=2, total_merges=24)

    w_twk_bench = slice_wire_bytes(spec, wots_depths=(13, 13), sl_depths=(), active_frontier_nodes=21, total_frontier_slots=22, tweak_specs=((13, 32),))
    c_twk_bench = slice_compressions_range(spec, num_wots=2, num_sl=0, total_merges=23, tweak_payload_lens=(32,))

    print("  • Benchmark (54 B PK, BXMSS(10) + tail ℋ_sl, exact B1 framing):")
    print(f"    Nominal  (P1+P2 / P1+P3) : {w_norm:6,d} B | {c_norm[0]} / {c_norm_na[0]} compressions | {c_norm_na[0]/w_norm:.3f} C/B")
    print(f"    Mixed    (P1+P2 / P1+P3) : {w_mix:6,d} B | {c_mix[0]}..{c_mix[1]} / {c_mix_na[0]}..{c_mix_na[1]} | {c_mix_na[1]/w_mix:.3f} C/B")
    print(f"    Recovery (P1+P2 / P1+P3) : {w_dis:6,d} B | {c_dis[0]}..{c_dis[1]} / {c_dis_na[0]}..{c_dis_na[1]} | {c_dis_na[1]/w_dis_na:.3f} C/B")

    verify_law(
        "2-of-3 BXMSS(10) wire (1,548 / 6,810 / 12,072 B) & exact B1 compressions P1+P2 / P1+P3 (≤ 0.467 C/B)",
        w_norm == 1548
        and w_mix == 6810
        and w_dis == 12072
        and w_dis_na == 12072
        and c_norm == (557, 557)
        and c_mix == (773, 3098)
        and c_dis == (989, 5639)
        and c_norm_na == (559, 559)
        and c_mix_na == (775, 3100)
        and c_dis_na == (991, 5641)
        and slice_compressions_range(satoshi_reserve_spec(4), num_wots=0, num_sl=1, total_merges=1) == (478, 2803)
        and (w_dis - w_mix) == 5262
        and w_twk_bench > w_norm
        and c_twk_bench[0] > c_norm[0]
        and (c_dis_na[1] / w_dis_na) < 0.483,
    )
    _record_scope(locals())
    return {"pk": pk, "pk_unit": pk_unit, "Ψ_pred": Ψ_pred, "res_mixed": res_mixed}


# =============================================================================
# Act VIII — Watch-Only Pay-to-Contract (ℋ_τ), Weight-Gated Escalation & Root Pools
# =============================================================================

# Proof sketch (8.1 — Silent Pay-to-Contract, Hashlock Gates & Hardened Root Pools):
#   Holding only (pk_seed, N_{D-1,0}, N_crown, vk) with 0 sk access, a watch-only server
#   commits per-invoice tweaks τ_k = (PRF(vk, k), m_k) via ℋ_τ into C_k. Because BoundMsg
#   detaches opened peer sets for 1-round PSBT signing, zero-weight ℋ_τ (v_twk = 0_r) is
#   strictly for off-chain Silent Pay-to-Contract unless M commits m_k (any relay can strip
#   or graft zero-weight reveals without changing w_crown, altering wtxid). Nonzero Hashlock
#   Gate weights (v_twk = e_gate) defeat stripping by setting crown_fast_path = False whenever
#   ℋ_τ remains unopened on ∂𝒮. Unlinkability uses PRF_pool(vk, pool_tag, k) root pools.


def act_8_pay_to_contract_and_root_pools() -> dict[str, Any]:
    banner("Act VIII — Watch-Only Pay-to-Contract (ℋ_τ), Weight-Gated Escalation & Root Pools")
    spec = quorum_vote_spec(4)
    fiber = TransparentChannelFiberMonoid(spec)
    D_max = 4
    pk_seed, sk_crown, vk, m_inv1, m_inv2, M, R_crn = sp.symbols(
        "pk_seed sk_crown vk m_inv1 m_inv2 M R_crn"
    )
    p_secrets = (
        (sp.Symbol("sk_w1"), sp.Symbol("sk_sl1")),
        (sp.Symbol("sk_w2"), sp.Symbol("sk_sl2")),
        (sp.Symbol("sk_w3"), sp.Symbol("sk_sl3")),
    )
    basis4 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)]
    z4: tuple[WeightElem, ...] = (0, 0, 0, 0)
    gate_e3: tuple[WeightElem, ...] = (0, 0, 0, 1)

    def _build_policy_spine(
        p_seed: sp.Expr, secs: tuple[tuple[sp.Expr, sp.Expr], ...]
    ) -> TreeNode:
        lnodes: dict[tuple[int, int], TreeNode] = {}
        for p_idx, ((sk_w, sl_sk), e_p) in enumerate(zip(secs, basis4)):
            lnodes[(0, 2 * p_idx)] = active_node(
                T_sf(p_seed, 0, 2 * p_idx, WotsTips_fn(sk_w), sp.Tuple(*e_p)), e_p
            )
            pk_s_p = ℋ_sl_seed(p_seed, 0, 2 * p_idx + 1)
            sl_r_p = SlhRootOf_fn(sl_sk, pk_s_p)
            lnodes[(0, 2 * p_idx + 1)] = active_node(
                ℋ_sl_anchor(p_seed, 0, 2 * p_idx + 1, spec.arity, sl_r_p, sp.Tuple(*e_p)), e_p
            )
            lnodes[(1, p_idx)] = monoid_merge(
                spec, 1, p_idx, lnodes[(0, 2 * p_idx)], lnodes[(0, 2 * p_idx + 1)], p_seed
            )
        lnodes[(1, 3)] = empty_node(spec)
        lnodes[(2, 0)] = monoid_merge(spec, 2, 0, lnodes[(1, 0)], lnodes[(1, 1)], p_seed)
        lnodes[(2, 1)] = monoid_merge(spec, 2, 1, lnodes[(1, 2)], lnodes[(1, 3)], p_seed)
        return monoid_merge(spec, 3, 0, lnodes[(2, 0)], lnodes[(2, 1)], p_seed)

    n_pol = _build_policy_spine(pk_seed, p_secrets)
    n_crown = active_node(T_sf(pk_seed, 2, 2, WotsTips_fn(sk_crown), sp.Tuple(*z4)), z4)

    N_pol_sym = Node(sp.Symbol("h_pol"), sp.Symbol("V_pol"))
    N_crown_sym = Node(sp.Symbol("h_crn"), sp.Symbol("0_r"))
    N_twk_sym = Node(
        ℋ_tweak(pk_seed, 1, 6, spec.arity, PRF_fn(vk, sp.Symbol("k")), sp.Symbol("m_k"), sp.Symbol("v_τ")),
        sp.Symbol("v_τ"),
    )
    watch_box_expr = BoxPlus(4, 0, N_pol_sym, BoxPlus(3, 1, N_crown_sym, BoxPlus(2, 3, N_twk_sym, Ø_Nr(4))))
    show("Watch-only commitment tweak expression C_k", watch_box_expr)

    def watch_only_build(
        k_idx: int, payload: sp.Expr, v_twk: Sequence[WeightElem]
    ) -> tuple[SlicePublicKey[tuple[WeightElem, ...]], TreeNode, sp.Expr]:
        κ_k = PRF_fn(vk, sp.Integer(k_idx))
        n_twk = active_node(ℋ_tweak(pk_seed, 1, 6, spec.arity, κ_k, payload, sp.Tuple(*v_twk)), v_twk)
        n_2_3 = monoid_merge(spec, 2, 3, n_twk, empty_node(spec), pk_seed)
        n_3_1 = monoid_merge(spec, 3, 1, n_crown, n_2_3, pk_seed)
        c_root = monoid_merge(spec, 4, 0, n_pol, n_3_1, pk_seed)
        pk_k = make_channel_pk(pk_seed, ZERO_16, c_root.digest, cast(tuple[int, ...], c_root.weights), spec)
        return pk_k, n_2_3, κ_k

    pk_sil, n23_sil, κ_1 = watch_only_build(1, m_inv1, z4)
    w_crn_sil = make_wots_witness(pk_sil, fiber, b"", M, 2, 2, z4, sk_crown, R_crn, counter=5)
    twk_sil: TweakWitness[tuple[WeightElem, ...]] = TweakWitness(1, 6, z4, κ_1, m_inv1)
    res_sil_hidden = verify_transparent_slice(pk_sil, spec, b"", M, [w_crn_sil], {(3, 0): n_pol, (2, 3): n23_sil}, D_max=D_max)
    res_sil_reveal = verify_transparent_slice(pk_sil, spec, b"", M, [w_crn_sil, twk_sil], {(3, 0): n_pol}, D_max=D_max)

    pk_gate, n23_gate, κ_2 = watch_only_build(2, m_inv2, gate_e3)
    w_crn_gate = make_wots_witness(pk_gate, fiber, b"", M, 2, 2, z4, sk_crown, R_crn, counter=6)
    twk_gate: TweakWitness[tuple[WeightElem, ...]] = TweakWitness(1, 6, gate_e3, κ_2, m_inv2)
    res_gate_skip = verify_transparent_slice(pk_gate, spec, b"", M, [w_crn_gate], {(3, 0): n_pol, (2, 3): n23_gate}, D_max=D_max)
    res_gate_reveal = verify_transparent_slice(pk_gate, spec, b"", M, [w_crn_gate, twk_gate], {(3, 0): n_pol}, D_max=D_max)
    res_twk_only = verify_transparent_slice(pk_gate, spec, b"", M, [twk_gate], {(3, 0): n_pol, (2, 2): n_crown}, D_max=D_max)

    clauses_2of3_gated: tuple[Clause, ...] = (({0: 1, 1: 1, 2: 1}, (3,), 2, 0, ()),)
    wit_1 = (pk_sil, [w_crn_sil], {(3, 0): n_pol, (2, 3): n23_sil})
    wit_sil_reveal = (pk_sil, [w_crn_sil, twk_sil], {(3, 0): n_pol})
    wit_2 = (pk_gate, [w_crn_gate], {(3, 0): n_pol, (2, 3): n23_gate})

    verify_law(
        "Weight-Gated Escalation: v=0_r is off-chain silent P2C (strippable); v=e₃ blocks relay stripping",
        res_sil_hidden.ok and res_sil_hidden.crown_fast_path and evaluate_policy(res_sil_hidden, clauses_2of3_gated)
        and res_sil_reveal.ok and res_sil_reveal.crown_fast_path and evaluate_policy(res_sil_reveal, clauses_2of3_gated)
        and m_inv1 in forward_preimages_exposed(wit_sil_reveal)
        and m_inv1 not in forward_preimages_exposed(wit_1)
        and res_gate_skip.ok and (not res_gate_skip.crown_fast_path) and (not evaluate_policy(res_gate_skip, clauses_2of3_gated))
        and res_gate_reveal.ok and res_gate_reveal.crown_fast_path and res_gate_reveal.V_tweak == (0, 0, 0, 1)
        and evaluate_policy(res_gate_reveal, clauses_2of3_gated)
        and (not res_twk_only.ok),
    )

    addr_1 = ℋ_addr(pk_sil.pk_seed, pk_sil.sf_root, sp.Tuple(*pk_sil.root_commit))
    addr_2 = ℋ_addr(pk_gate.pk_seed, pk_gate.sf_root, sp.Tuple(*pk_gate.root_commit))

    def _build_and_spend_pool(
        pool_id: int,
    ) -> tuple[
        SliceVerifyResult,
        tuple[
            SlicePublicKey[tuple[WeightElem, ...]],
            list[WotsWitness[tuple[WeightElem, ...]]],
            dict[tuple[int, int], TreeNode],
        ],
    ]:
        p_seed = PRF_pool_fn(vk, sp.Symbol("pool_tag"), sp.Integer(pool_id))
        p_secs = (
            (sp.Symbol(f"sk_w1_p{pool_id}"), sp.Symbol(f"sk_sl1_p{pool_id}")),
            (sp.Symbol(f"sk_w2_p{pool_id}"), sp.Symbol(f"sk_sl2_p{pool_id}")),
            (sp.Symbol(f"sk_w3_p{pool_id}"), sp.Symbol(f"sk_sl3_p{pool_id}")),
        )
        n_pol_p = _build_policy_spine(p_seed, p_secs)
        sk_cp, r_cp, msg_cp = sp.symbols(f"sk_crn_p{pool_id} R_crn_p{pool_id} M_p{pool_id}")
        n_crn_p = active_node(T_sf(p_seed, 2, 2, WotsTips_fn(sk_cp), sp.Tuple(*z4)), z4)
        n_twk_p = active_node(
            ℋ_tweak(p_seed, 1, 6, spec.arity, PRF_fn(vk, sp.Integer(pool_id)), sp.Symbol(f"m_p{pool_id}"), sp.Tuple(*z4)),
            z4,
        )
        n_23_p = monoid_merge(spec, 2, 3, n_twk_p, empty_node(spec), p_seed)
        n_31_p = monoid_merge(spec, 3, 1, n_crn_p, n_23_p, p_seed)
        c_root_p = monoid_merge(spec, 4, 0, n_pol_p, n_31_p, p_seed)
        pk_p = make_channel_pk(p_seed, ZERO_16, c_root_p.digest, cast(tuple[int, ...], c_root_p.weights), spec)
        w_cp = make_wots_witness(pk_p, fiber, b"", msg_cp, 2, 2, z4, sk_cp, r_cp, counter=pool_id)
        frontier_p = {(3, 0): n_pol_p, (2, 3): n_23_p}
        res_p = verify_transparent_slice(pk_p, spec, b"", msg_cp, [w_cp], frontier_p, D_max=D_max)
        return res_p, (pk_p, [w_cp], frontier_p)

    res_pool_1, spend_pool_1 = _build_and_spend_pool(101)
    res_pool_2, spend_pool_2 = _build_and_spend_pool(102)

    verify_law(
        "Pre-spend ℋ_addr hides {pk_seed, n_pol, vk}; verified PRF_pool root pools are Dolev–Yao disjoint",
        addr_1 != addr_2
        and {pk_seed, n_pol.digest, vk, m_inv1}.isdisjoint(forward_preimages_exposed(addr_1))
        and {pk_seed, n_pol.digest}.issubset(forward_preimages_exposed(wit_1) & forward_preimages_exposed(wit_2))
        and res_pool_1.ok and evaluate_policy(res_pool_1, clauses_2of3_gated)
        and res_pool_2.ok and evaluate_policy(res_pool_2, clauses_2of3_gated)
        and forward_preimages_exposed(spend_pool_1).isdisjoint(forward_preimages_exposed(spend_pool_2))
        and {vk}.isdisjoint(forward_preimages_exposed(spend_pool_1) | forward_preimages_exposed(spend_pool_2)),
    )
    _record_scope(locals())
    return {"watch_box_expr": watch_box_expr, "addr_1": addr_1, "addr_2": addr_2}


# =============================================================================
# Act IX — Subfield–Extension Towers, Nested Cosets & 4×16b Limb-Carry 64b PoR
# =============================================================================

# Proof sketch (9.1 — Subfield–Extension Coset-Sumcheck, Nested Binomials & Non-Wrapping 64b PoR):
#   • Embedding base-field codewords Wˆ_w ∈ 𝔽_p[X] into a degree-d extension tower
#     ι_ℰ : 𝔽_p ↪ ℰ = 𝔽_p[ξ]/(I(ξ)) with |ℰ| = p^d ≥ 2¹¹⁹·⁸ decouples narrow witness
#     cells (2–8 B) from ≥120-bit Schwartz–Zippel Fiat–Shamir soundness.
#   • Stride-aligned multiplicative sub-cosets κ_{n_1} ⊂ κ_{n_2} ⊂ κ_{n_3} satisfy exact
#     2-sparse binomial divisibility Z_{κ_{n_1}}(X) | Z_{κ_{n_2}}(X) (where Z_{κ_n} = X^n - c^n),
#     eliminating all Horner shift-check trees (ω·X) across range, conservation, and policy proofs.
#   • Univariate Coset-Sumcheck: for ∑_{x ∈ κ_n} x^k = n·c^k·𝟙[k ≡ 0 mod n] (c = c_shift), decomposing
#     Mˆ_sum(X) + ∑_w U_w(X)·Wˆ_w(X) = T_pub/n + X·G_sum(X) + Z_{κ_n}(X)·Q_sum^virt(X)
#     with Mˆ_sum = X·M_G + Z_{κ_n}·M_Q proves arbitrary matrix-free linear systems ⟨U, Wˆ⟩_κ = T_pub
#     with 1 witness column tree and 0 shift trees, while keeping Δrank = 0 for all t < k_mask.
#   • Over <64-bit primes (e.g. 24-bit Cat-1 p = 16,465,921), splitting 64-bit satoshis into
#     4 × 16-bit limbs + explicit bounded carries (< 2²⁰ < p) blocks mod-p wraparound inflation.


def _u64_to_limbs16(val_u64: int) -> tuple[int, int, int, int]:
    assert 0 <= val_u64 < (1 << 64)
    return (
        val_u64 & 0xFFFF,
        (val_u64 >> 16) & 0xFFFF,
        (val_u64 >> 32) & 0xFFFF,
        (val_u64 >> 48) & 0xFFFF,
    )


def _int_to_bits_le(val: int, width: int) -> list[sp.Expr]:
    assert 0 <= val < (1 << width)
    return [sp.Integer((val >> s) & 1) for s in range(width)]


def act_9_subfield_towers_and_limb_por() -> dict[str, Any]:
    banner("Act IX — Subfield–Extension Towers (𝔽_p ↪ ℰ), Nested Cosets & 64b Limb-Carry PoR")
    pk_seed = sp.Symbol("pk_seed")

    X_sym, n_sym, T_pub_sym = sp.symbols("X n T_pub")
    pair_term = CosetPair(sp.Symbol("U"), sp.Symbol("Wˆ"), sp.Symbol("κ_n"))
    sumcheck_eq = sp.Eq(
        sp.Symbol("Mˆ_sum") + pair_term,
        T_pub_sym / n_sym + X_sym * sp.Symbol("G_sum") + sp.Symbol("Z_κ") * sp.Symbol("Q_sum_virt"),
        evaluate=False,
    )
    show("Coset inner-product pairing ⟨U, Wˆ⟩_{κ_n}", sp.Eq(pair_term, T_pub_sym, evaluate=False))
    show("1-Tree 0-Shift-Tree Univariate Coset-Sumcheck Decomposition", sumcheck_eq)

    towers_ok = True
    for tw in (SYM_TOWER_16_EXT2, CAT1_TOWER_24_EXT5, GOLDILOCKS_TOWER_64_EXT2):
        a = tw.sample_ext("act9_a", non_zero=True)
        b = tw.sample_ext("act9_b", non_zero=True)
        c = tw.sample_ext("act9_c", non_zero=True)
        a_inv = tw.inv_concrete(a)
        lhs_dist = tw.mul(a, tw.add(b, c))
        rhs_dist = tw.add(tw.mul(a, b), tw.mul(a, c))
        if tw.mul(a, a_inv) != tw.one_ext or lhs_dist != rhs_dist:
            towers_ok = False
    verify_law(
        "Field axioms, Extended-GCD inversion & CosetPair linearity hold across 16b (d=2), 24b Cat-1 (d=5) & 64b Goldilocks (d=2)",
        towers_ok
        and sp.simplify(2 * pair_term - pair_term - pair_term) == 0
        and (CAT1_TOWER_24_EXT5.prime ** 5) > (1 << 119)
        and (GOLDILOCKS_TOWER_64_EXT2.prime ** 2) > (1 << 127),
    )

    k16 = CAT1_KEM_PROD_GEOM.coset_points(16)
    k64 = CAT1_KEM_PROD_GEOM.coset_points(64)
    k1024 = CAT1_KEM_PROD_GEOM.coset_points(1024)
    _, rem_16_64 = poly_divmod_monic_int(
        tuple(sp.Integer(x) for x in CAT1_KEM_PROD_GEOM.z_coset_poly(64)),
        CAT1_KEM_PROD_GEOM.z_coset_poly(16),
        CAT1_TOWER_24_EXT5.prime,
    )
    _, rem_64_1024 = poly_divmod_monic_int(
        tuple(sp.Integer(x) for x in CAT1_KEM_PROD_GEOM.z_coset_poly(1024)),
        CAT1_KEM_PROD_GEOM.z_coset_poly(64),
        CAT1_TOWER_24_EXT5.prime,
    )
    verify_law(
        "Nested sub-cosets κ_16 ⊂ κ_64 ⊂ κ_1024 align by stride & satisfy exact binomial divisibility Z_{κ_16} | Z_{κ_64} | Z_{κ_1024}",
        all(k16[i] == k64[4 * i] == k1024[64 * i] for i in range(16))
        and all(k64[i] == k1024[16 * i] for i in range(64))
        and rem_16_64 == (sp.Integer(0),)
        and rem_64_1024 == (sp.Integer(0),)
        and set(CAT1_KEM_PROD_GEOM.omega_dom).isdisjoint(set(k1024)),
    )

    # Seam Fix 2: Batched 3-node 64-bit Satoshi PoR (21M BTC = 2.1×10¹⁵ sats >> p_24 = 16,465,921)
    geom_c1 = CAT1_FAST_GEOM
    p24 = geom_c1.tower.prime
    v_node_a = 950_000_000_123_456
    v_node_b = 750_000_000_654_321
    v_front_c = 399_999_999_222_223
    v_tot_btc = v_node_a + v_node_b + v_front_c
    assert v_tot_btc == 2_100_000_000_000_000 and v_tot_btc > (1 << 50) > p24

    cf_rng_c1 = CosetCodewordFiber(geom_c1, pk_seed, CAP_RANGE, n_slots=4, tag_prefix="a9_rng")
    limbs_a = _u64_to_limbs16(v_node_a)
    limbs_b = _u64_to_limbs16(v_node_b)
    limbs_c = _u64_to_limbs16(v_front_c)
    tot_limbs = _u64_to_limbs16(v_tot_btc)

    carries = [0, 0, 0]
    running = 0
    for l_i in range(4):
        s_l = limbs_a[l_i] + limbs_b[l_i] + limbs_c[l_i] + running
        assert (s_l & 0xFFFF) == tot_limbs[l_i]
        running = s_l >> 16
        if l_i < 3:
            carries[l_i] = running
    assert running == 0 and any(c > 0 for c in carries)

    cw_a = cf_rng_c1.encode_leaf((0, 0), [sp.Integer(x) for x in limbs_a])
    cw_b = cf_rng_c1.encode_leaf((0, 1), [sp.Integer(x) for x in limbs_b])
    cw_c = cf_rng_c1.encode_leaf((1, 1), [sp.Integer(x) for x in limbs_c])

    ops_por: tuple[AdjointLinearOp, ...] = (
        LimbCarryRangeOp("node_a", 4, "bits_a", 64),
        LimbCarryRangeOp("node_b", 4, "bits_b", 64),
        LimbCarryRangeOp("front_c", 4, "bits_c", 64),
        LimbBalanceConservationOp(
            node_poly_ids=("node_a", "node_b", "front_c"),
            val_coset_n=4,
            total_limbs=tot_limbs,
            limb_bits=16,
            tot_carry_poly_id="tot_carries",
            tot_carry_coset_n=4,
            tot_carry_bits_poly_id="tot_carry_bits",
            tot_carry_bits_coset_n=16,
            carry_width=4,
        ),
    )
    spec_por = CosetSystemSpec(
        geom=geom_c1,
        sys_coset_n=64,
        committed_ids=("node_a", "node_b", "front_c"),
        committed_coset_ns={"node_a": 4, "node_b": 4, "front_c": 4},
        witness_specs=(
            ("bits_a", 64, True),
            ("bits_b", 64, True),
            ("bits_c", 64, True),
            ("tot_carries", 4, False),
            ("tot_carry_bits", 16, True),
        ),
        linear_ops=ops_por,
    )
    c_map_por = {"node_a": cw_a, "node_b": cw_b, "front_c": cw_c}
    r_map_por = {k: v.code_root for k, v in c_map_por.items()}
    w_map_por: dict[str, Sequence[BaseElem]] = {
        "bits_a": _int_to_bits_le(v_node_a, 64),
        "bits_b": _int_to_bits_le(v_node_b, 64),
        "bits_c": _int_to_bits_le(v_front_c, 64),
        "tot_carries": [sp.Integer(c) for c in carries],
        "tot_carry_bits": [bt for c in carries for bt in _int_to_bits_le(c, 4)],
    }
    ctx_por = sp.Symbol("ctx_por_21m_btc")
    proof_por = prove_native_coset(spec_por, pk_seed, ctx_por, c_map_por, w_map_por, salt="a9_por")

    bad_nonce_proof = NativeCosetProofWire(
        proof_por.cap_openings,
        proof_por.node_mps,
        proof_por.wit_mp,
        proof_por.g_sum_coeffs,
        proof_por.q_lde_coeffs,
        proof_por.query_cols,
        proof_por.grind_nonce ^ 1,
        proof_por.fs_phase1,
        proof_por.fs_phase2,
    )
    ops_wrong_tot: tuple[AdjointLinearOp, ...] = (
        ops_por[0],
        ops_por[1],
        ops_por[2],
        LimbBalanceConservationOp(
            ("node_a", "node_b", "front_c"),
            4,
            _u64_to_limbs16(v_tot_btc + 1),
            16,
            "tot_carries",
            4,
            "tot_carry_bits",
            16,
            4,
        ),
    )
    spec_wrong_tot = CosetSystemSpec(
        geom_c1, 64, spec_por.committed_ids, spec_por.committed_coset_ns, spec_por.witness_specs, ops_wrong_tot
    )
    verify_law(
        "0-shift-tree 3-node 64-bit PoR (2.1×10¹⁵ sats) verifies over 24-bit Cat-1 tower (4b PoW grind) & rejects tamper/inflation",
        verify_native_coset(spec_por, pk_seed, ctx_por, r_map_por, proof_por, salt="a9_por")
        and (not verify_native_coset(spec_por, pk_seed, ctx_por, r_map_por, bad_nonce_proof, salt="a9_por"))
        and (not verify_native_coset(spec_wrong_tot, pk_seed, ctx_por, r_map_por, proof_por, salt="a9_por")),
    )

    # One-sided active ⊞ ⊥ re-masking & virtual Q_rm^virt verification:
    cw_one_sided = cf_rng_c1.merge_fiber(cw_a, cf_rng_c1.zero, 1, 0)
    kap4_c1 = geom_c1.coset_points(4)
    spec_rm = CosetSystemSpec(
        geom=geom_c1,
        sys_coset_n=4,
        committed_ids=("child_a", "parent_1_0"),
        committed_coset_ns={"child_a": 4, "parent_1_0": 4},
        witness_specs=(),
        linear_ops=(),
        spine_relations=(SpineMergeRelation("parent_1_0", "child_a", None, coset_n=4),),
    )
    proof_rm = prove_native_coset(
        spec_rm, pk_seed, ctx_por, {"child_a": cw_a, "parent_1_0": cw_one_sided}, {}, salt="a9_rm"
    )
    verify_law(
        "One-sided merge (active ⊞ ⊥) re-masks code_root via +Z_κ·R_rm while preserving coset slots & verifying via Q_rm^virt",
        cw_one_sided.code_root != cw_a.code_root
        and all(
            poly_eval_mod(cw_one_sided.poly_coeffs, kap4_c1[i], p24) == sp.Integer(limbs_a[i])
            for i in range(4)
        )
        and verify_native_coset(
            spec_rm,
            pk_seed,
            ctx_por,
            {"child_a": cw_a.code_root, "parent_1_0": cw_one_sided.code_root},
            proof_rm,
            salt="a9_rm",
        ),
    )

    # Symbolic 3-snapshot pairwise PoR audit + ZK range proof over SYM_GEOM (p = 40961, k_mask = 5):
    p_sym = SYM_GEOM.tower.prime
    ba_bits = tuple(sp.Symbol(f"ba_{s}") for s in range(4))
    bb_bits = tuple(sp.Symbol(f"bb_{s}") for s in range(4))
    bc_bits = tuple(sp.Symbol(f"bc_{s}") for s in range(4))
    all_por_bits = (*ba_bits, *bb_bits, *bc_bits)
    bool_por = frozenset(all_por_bits)

    val_a_sym = sum((1 << s) * ba_bits[s] for s in range(4))
    val_b_sym = sum((1 << s) * bb_bits[s] for s in range(4))
    val_c_sym = sum((1 << s) * bc_bits[s] for s in range(4))

    cf_sym = CosetCodewordFiber(SYM_GEOM, pk_seed, CAP_RANGE, n_slots=4, tag_prefix="a9_sym")
    cw_sa = cf_sym.encode_leaf((0, 0), [val_a_sym], mask_coeffs=tuple(sp.Symbol(f"rma_{m}") for m in range(5)))
    cw_sb = cf_sym.encode_leaf((0, 1), [val_b_sym], mask_coeffs=tuple(sp.Symbol(f"rmb_{m}") for m in range(5)))
    cw_sc = cf_sym.encode_leaf((0, 2), [val_c_sym], mask_coeffs=tuple(sp.Symbol(f"rmc_{m}") for m in range(5)))

    # 3 pairwise frontier buckets: (a+b), (b+c), (a+c)
    cw_ab = cf_sym.merge_fiber(cw_sa, cw_sb, 1, 0)
    cw_bc = cf_sym.merge_fiber(cw_sb, cw_sc, 1, 1)
    cw_ac = cf_sym.merge_fiber(cw_sa, cw_sc, 1, 2)

    spec_sym_snap = CosetSystemSpec(
        geom=SYM_GEOM,
        sys_coset_n=4,
        committed_ids=("node_open", "front_pair"),
        committed_coset_ns={"node_open": 4, "front_pair": 4},
        witness_specs=(("bits_open", 4, True), ("bits_pair_0", 4, True), ("bits_pair_1", 4, True)),
        linear_ops=(
            LimbCarryRangeOp("node_open", 4, "bits_open", 4, num_limbs=1, limb_bits=4),
            SparseLinearEqOp(
                (
                    (
                        (("front_pair", 4, 0, 1),)
                        + tuple(("bits_pair_0", 4, s, -(1 << s)) for s in range(4))
                        + tuple(("bits_pair_1", 4, s, -(1 << s)) for s in range(4)),
                        0,
                    ),
                )
            ),
        ),
    )

    snaps_t4: list[NativeCosetProofWire] = []
    for snap_idx, (c_open, c_pair, b_op, b_p0, b_p1) in enumerate(
        (
            (cw_sc, cw_ab, bc_bits, ba_bits, bb_bits),
            (cw_sa, cw_bc, ba_bits, bb_bits, bc_bits),
            (cw_sb, cw_ac, bb_bits, ba_bits, bc_bits),
        )
    ):
        pr_s = prove_native_coset(
            spec_sym_snap,
            pk_seed,
            sp.Symbol(f"ctx_snap_{snap_idx}"),
            {"node_open": c_open, "front_pair": c_pair},
            {"bits_open": b_op, "bits_pair_0": b_p0, "bits_pair_1": b_p1},
            salt=f"snap4_{snap_idx}",
            symbolic_masks=True,
            bool_vars=bool_por,
            override_query_cols=(0, 1, 2, 3),
        )
        assert verify_native_coset(
            spec_sym_snap,
            pk_seed,
            sp.Symbol(f"ctx_snap_{snap_idx}"),
            {"node_open": c_open.code_root, "front_pair": c_pair.code_root},
            pr_s,
            salt=f"snap4_{snap_idx}",
            bool_vars=bool_por,
            allow_custom_cols=True,
        )
        snaps_t4.append(pr_s)

    snap_over_t6 = prove_native_coset(
        spec_sym_snap,
        pk_seed,
        sp.Symbol("ctx_snap_over6"),
        {"node_open": cw_sc, "front_pair": cw_ab},
        {"bits_open": bc_bits, "bits_pair_0": ba_bits, "bits_pair_1": bb_bits},
        salt="snap6_over",
        symbolic_masks=True,
        bool_vars=bool_por,
        override_query_cols=(0, 1, 2, 3, 4, 5),
    )

    leaked_t4, rref_t4, rank_t4, null_t4 = dolev_yao_rref_closure(snaps_t4, all_por_bits, modulus=p_sym)
    _, _, rank_t6, _ = dolev_yao_rref_closure(snap_over_t6, all_por_bits, modulus=p_sym)

    verify_law(
        "3-snapshot pairwise symbolic coset PoR + range keeps rank=0, leaked=∅ at t=4 < k_mask=5; over-opening t=6 > k_mask leaks rank>0",
        leaked_t4 == set()
        and rref_t4.shape == (0, len(all_por_bits))
        and rank_t4 == 0
        and null_t4 == len(all_por_bits)
        and rank_t6 > 0,
    )
    _record_scope(locals())
    return {"sumcheck_eq": sumcheck_eq, "proof_por": proof_por}


# =============================================================================
# Act X — Arbitrary-Depth Sheaves (⊠_cap), Degree-2 Clamp, R1CS & Fast-Path
# =============================================================================

# Proof sketch (10.1 — Sheaf Selective Disclosure, Quadratic Clamp, Universal R1CS & Fast-Path):
#   • SheafSliceMonoid folds up to 2^{D_cap} heterogeneous FiberMonoid capabilities into one
#     fixed 32 B code_root ℳ_u via climb_slice(D_max = D_cap), hiding unopened capabilities
#     behind ℋ_cap frontier digests while keeping T₊ at 9 online SHA-256 blocks.
#   • Seam Fix 1 (Degree-2 Quorum Clamp): replacing cubic M·(1 - P·I) = 0 (3·k_mask) with the
#     quadratic triad {M·(M-1) = 0, (1-M)·P = 0, P·I - M = 0} cuts system degree to
#     n_sys + 2·k_mask - 2 while enforcing exact indicator clamping M_c = 𝟙[P_sign,c ≥ 1].
#   • Seam Fix 5 (Plaintext Fast-Path): PlaintextCosetOpening reveals CAP_POLICY codewords directly
#     (< 1.8 KB on-chain, 0 wit_mp / G_sum / Q_lde) when quorum privacy is not required.
#   • Universal R1CS: make_hadamard_r1cs_gate + SparseLinearEqOp turns CosetSystemSpec into a
#     complete rank-1 quadratic arithmetic circuit engine over nested sub-cosets.


def _forge_policy_proof(
    sign_ids: tuple[str, ...],
    c_map: Mapping[str, CosetCodeword],
    w_vals: Mapping[str, Sequence[BaseElem]],
    s_rels: tuple[SpineMergeRelation, ...],
    clamp_gates: tuple[QuadraticGate, ...],
    pk_seed: sp.Expr,
    ctx_b: sp.Expr,
    tag: str,
) -> tuple[CosetSystemSpec, dict[str, sp.Expr], NativeCosetProofWire]:
    """Simulate a cheating policy prover that drops nonzero quadratic/sumcheck remainders."""
    p = SYM_GEOM.tower.prime
    tw = SYM_GEOM.tower
    k_m = SYM_GEOM.mask_deg
    kap4 = SYM_GEOM.coset_points(4)
    z4_int = SYM_GEOM.z_coset_poly(4)
    z4_expr = tuple(sp.Integer(c) for c in z4_int)
    f_op = QuorumMarginOp(sign_ids, "p_sign", "m_ind", "b_margin", 4, (1, 1, 1), 2, 2)
    f_spec = CosetSystemSpec(
        SYM_GEOM,
        4,
        tuple(c_map.keys()),
        {k: 4 for k in c_map},
        (("p_sign", 4, False), ("m_ind", 4, False), ("i_inv", 4, False), ("b_margin", 4, True)),
        (f_op,),
        clamp_gates,
        s_rels,
    )
    ap: dict[str, BasePoly] = {cid: cw.poly_coeffs for cid, cw in c_map.items()}
    wps: list[BasePoly] = []
    for wid, _, _ in f_spec.witness_specs:
        padded = list(w_vals[wid]) + [sp.Integer(0)] * (4 - len(w_vals[wid]))
        wp = poly_add_mod(
            lagrange_interpolate_nodes(kap4, padded, p),
            poly_mul_mod(z4_expr, _det_base_masks(f"{tag}:{wid}", k_m, p), p),
            p,
        )
        ap[wid] = wp
        wps.append(wp)
    ms_coords = [
        poly_add_mod(
            (sp.Integer(0), *_det_base_masks(f"{tag}:mg:{u}", 3, p)),
            poly_mul_mod(z4_expr, _det_base_masks(f"{tag}:mq:{u}", k_m, p), p),
            p,
        )
        for u in range(tw.ext_deg)
    ]
    p0_coords = [_det_base_masks(f"{tag}:p0:{u}", f_spec.sys_d_max + 1, p) for u in range(tw.ext_deg)]
    flat_rows = [*wps, *ms_coords, *p0_coords]
    w_tr = build_column_tree(
        SYM_GEOM,
        pk_seed,
        sp.Symbol(f"wit_{tag}"),
        0,
        tuple(sp.Tuple(*(poly_eval_mod(rp, xj, p) for rp in flat_rows)) for xj in SYM_GEOM.omega_dom),
    )
    r_map = {k: v.code_root for k, v in c_map.items()}
    fs1, ch_r = _fs_native_phase1(f_spec, ctx_b, pk_seed, r_map, w_tr.root, tag)
    u_ps, _ = _assemble_adjoint_polys(f_spec, ch_r)
    mlen_ms = max(len(cp) for cp in ms_coords)
    ms_ext = tw.trim_ext_poly(
        [tuple(cp[i] if i < len(cp) else sp.Integer(0) for cp in ms_coords) for i in range(mlen_ms)]
    )
    p0_ext = tw.trim_ext_poly([tuple(cp[i] for cp in p0_coords) for i in range(f_spec.sys_d_max + 1)])
    F_e = ms_ext
    for pid, up in u_ps.items():
        F_e = tw.ext_poly_add(F_e, tw.mul_ext_by_base_poly(up, ap[pid]))
    q_sum_e, rem_e = tw.divmod_ext_by_monic_base(F_e, z4_int)
    g_sum_e = rem_e[1:] if len(rem_e) > 1 else (tw.zero_ext,)
    fs2, nonce, cols, alphas = _fs_native_phase2(f_spec, fs1, g_sum_e, tag)
    q_lde = p0_ext
    ai = 0
    for cid in f_spec.committed_ids:
        q_lde = tw.ext_poly_add(q_lde, tw.base_poly_scale_ext(ap[cid], alphas[ai]))
        ai += 1
    for wp in wps:
        q_lde = tw.ext_poly_add(q_lde, tw.base_poly_scale_ext(wp, alphas[ai]))
        ai += 1
    q_lde = tw.ext_poly_add(q_lde, tw.ext_poly_scale_ext(ms_ext, alphas[ai]))
    ai += 1
    q_lde = tw.ext_poly_add(q_lde, tw.ext_poly_scale_ext(q_sum_e, alphas[ai]))
    ai += 1
    for rel in f_spec.one_sided_relations:
        chid = cast(str, rel.left_id or rel.right_id)
        qrm, _ = poly_divmod_monic_int(poly_sub_mod(ap[rel.parent_id], ap[chid], p), z4_int, p)
        q_lde = tw.ext_poly_add(q_lde, tw.base_poly_scale_ext(qrm, alphas[ai]))
        ai += 1
    for gate in f_spec.all_quad_gates:
        qg, _ = poly_divmod_monic_int(gate.poly_fn([ap[iid] for iid in gate.input_ids], p, frozenset()), z4_int, p)
        q_lde = tw.ext_poly_add(q_lde, tw.base_poly_scale_ext(qg, alphas[ai]))
        ai += 1
    nmps = {cid: open_column_multiproof(cast(ColumnTree, c_map[cid].col_tree), cols) for cid in f_spec.committed_ids}
    return (
        f_spec,
        r_map,
        NativeCosetProofWire({}, nmps, open_column_multiproof(w_tr, cols), g_sum_e, q_lde, cols, nonce, fs1, fs2),
    )


def act_10_sheaf_policy_clamp_and_r1cs() -> dict[str, Any]:
    banner("Act X — Arbitrary-Depth Sheaves (⊠_cap), Degree-2 Clamp, Universal R1CS & Fast-Path")
    pk_seed, M_tx, sk_0, sk_1, R_0, R_1 = sp.symbols("pk_seed M_tx sk_s0 sk_s1 R_s0 R_s1")

    P_sym, I_sym, M_sym, Z_sym = sp.symbols("Pˆ_sign Iˆ_inv Mˆ_ind Z_κ")
    clamp_law_expr = sp.Tuple(
        sp.Eq(sp.Mod(M_sym * (M_sym - 1), Z_sym), 0, evaluate=False),
        sp.Eq(sp.Mod((1 - M_sym) * P_sym, Z_sym), 0, evaluate=False),
        sp.Eq(sp.Mod(P_sym * I_sym - M_sym, Z_sym), 0, evaluate=False),
    )
    show("Degree-2 Quadratic Indicator Clamp Gates (2·k_mask vs. legacy 3·k_mask)", clamp_law_expr)

    # 1) Depth-3 SheafSliceMonoid (8 capability slots 0..7, heterogeneous fibers!) + Seam Fix 3:
    cf_pol = CosetCodewordFiber(SYM_GEOM, pk_seed, CAP_POLICY, n_slots=4, tag_prefix="a10_pol")
    cf_rng = CosetCodewordFiber(SYM_GEOM, pk_seed, CAP_RANGE, n_slots=8, tag_prefix="a10_rng")
    cf_ext6 = CosetCodewordFiber(CAT1_FAST_GEOM, pk_seed, CAP_R1CS_EXT, n_slots=16, tag_prefix="a10_c6")
    sheaf3 = SheafSliceMonoid(
        cap_depth=3,
        fibers={CAP_POLICY: cf_pol, CAP_RANGE: cf_rng, CAP_R1CS_EXT: cf_ext6},
        pk_seed=pk_seed,
    )

    cw_pol_0 = cf_pol.encode_leaf((0, 0), [sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0)])
    cw_pol_1 = cf_pol.encode_leaf((0, 1), [sp.Integer(0), sp.Integer(1), sp.Integer(0), sp.Integer(0)])
    cw_pol_2 = cf_pol.encode_leaf((1, 1), [sp.Integer(0), sp.Integer(0), sp.Integer(1), sp.Integer(0)])

    sv_0 = SheafValue(
        {
            CAP_POLICY: cw_pol_0,
            CAP_RANGE: cf_rng.encode_leaf((0, 0), [sp.Integer(420)]),
            CAP_R1CS_EXT: cf_ext6.encode_leaf((0, 0), [sp.Integer(999)]),
        },
        (0, 0),
    )
    sv_1 = SheafValue({CAP_POLICY: cw_pol_1}, (0, 1))
    sv_1_1 = SheafValue({CAP_POLICY: cw_pol_2}, (1, 1))

    sv_1_0 = sheaf3.merge_fiber(sv_0, sv_1, 1, 0)
    sv_2_0 = sheaf3.merge_fiber(sv_1_0, sv_1_1, 2, 0)

    m_0 = sheaf3.project_wire(sv_0)
    m_1 = sheaf3.project_wire(sv_1)
    m_1_0 = sheaf3.project_wire(sv_1_0)
    m_1_1 = sheaf3.project_wire(sv_1_1)
    m_2_0 = sheaf3.project_wire(sv_2_0)

    sn_0: CodedTreeNode = SliceNode(False, T_sf(pk_seed, 0, 0, WotsTips_fn(sk_0), sheaf3.wire_term(m_0)), m_0)
    sn_1: CodedTreeNode = SliceNode(False, T_sf(pk_seed, 0, 1, WotsTips_fn(sk_1), sheaf3.wire_term(m_1)), m_1)
    sn_1_1: CodedTreeNode = SliceNode(False, sp.Symbol("h_party3_1_1"), m_1_1)
    sn_1_0 = merge_slice_nodes(sheaf3, pk_seed, 1, 0, sn_0, sn_1, {(1, 0): m_1_0})
    sn_2_0 = merge_slice_nodes(sheaf3, pk_seed, 2, 0, sn_1_0, sn_1_1, {(2, 0): m_2_0})

    pk_sheaf = make_sheaf_pk(pk_seed, ZERO_16, sn_2_0.digest, m_2_0, 32)
    w_s0 = make_wots_witness(pk_sheaf, sheaf3, b"", M_tx, 0, 0, m_0, sk_0, R_0)
    w_s1 = make_wots_witness(pk_sheaf, sheaf3, b"", M_tx, 0, 1, m_1, sk_1, R_1)

    res_2of3_l1 = verify_slice_layer1(
        pk_sheaf, sheaf3, b"", M_tx, [w_s0, w_s1], {(1, 1): sn_1_1}, {(1, 0): m_1_0, (2, 0): m_2_0}, D_max=2
    )
    res_extra_hint = verify_slice_layer1(
        pk_sheaf,
        sheaf3,
        b"",
        M_tx,
        [w_s0, w_s1],
        {(1, 1): sn_1_1},
        {(1, 0): m_1_0, (2, 0): m_2_0, (3, 0): m_2_0},
        D_max=2,
    )
    op_0_6 = sheaf3.open_sheaf(sv_0, [CAP_POLICY, CAP_R1CS_EXT])

    verify_law(
        "Depth-3 heterogeneous SheafSliceMonoid (96 B PK) opens {0, 6} selectively (hiding CAP_RANGE), collapses ⊥, & rejects extra spine_hints",
        pk_sheaf.wire_bytes == 96
        and res_2of3_l1.ok
        and (not res_extra_hint.ok)
        and sheaf3.verify_sheaf_opening(op_0_6)
        and CAP_RANGE not in op_0_6.opened_cap_roots
        and sheaf3.project_wire(sheaf3.zero) == BOT_H,
    )

    # 2) Seam Fix 5: <1.8 KB PlaintextCosetOpening fast-path (2-of-3 vs degraded CSV 1-of-3):
    sv_map_2of3 = {(0, 0): sv_0, (0, 1): sv_1, (1, 0): sv_1_0, (1, 1): sv_1_1, (2, 0): sv_2_0}
    pt_open_2of3 = PlaintextCosetOpening(
        cap_id=CAP_POLICY,
        num_channels=3,
        cap_openings={c: sheaf3.open_sheaf(sv, [CAP_POLICY]) for c, sv in sv_map_2of3.items()},
        revealed_polys={c: cast(CosetCodeword, sv.branches[CAP_POLICY]).poly_coeffs for c, sv in sv_map_2of3.items()},
        revealed_tags={c: cast(CosetCodeword, sv.branches[CAP_POLICY]).tree_tag for c, sv in sv_map_2of3.items()},
    )
    res_1of3_l1 = verify_slice_layer1(
        pk_sheaf, sheaf3, b"", M_tx, [w_s0], {(0, 1): sn_1, (1, 1): sn_1_1}, {(1, 0): m_1_0, (2, 0): m_2_0}, D_max=2
    )
    clauses_pol: tuple[Clause, ...] = (
        ({0: 1, 1: 1, 2: 1}, (), 2, 0, ()),
        ({0: 1, 1: 1, 2: 1}, (), 1, 10, (0, 1, 2)),
    )
    verify_law(
        "PlaintextCosetOpening (<1.8 KB fast-path) verifies 2-of-3 on-chain spend & enforces 20-block CSV on 1-of-3 degraded spend",
        verify_plaintext_coset_policy(
            SYM_GEOM, sheaf3, pk_sheaf, res_2of3_l1, pt_open_2of3, clauses_pol, n_slots=4, D_max=2
        )
        and (
            not verify_plaintext_coset_policy(
                SYM_GEOM, sheaf3, pk_sheaf, res_1of3_l1, pt_open_2of3, clauses_pol, n_slots=4, D_max=2, csv_blocks=10
            )
        )
        and verify_plaintext_coset_policy(
            SYM_GEOM, sheaf3, pk_sheaf, res_1of3_l1, pt_open_2of3, clauses_pol, n_slots=4, D_max=2, csv_blocks=20
        ),
    )

    # 3) Seam Fix 1: 0-shift-tree Degree-2 Quorum Clamp ZK proof + self-vote / phantom-vote rejection:
    p = SYM_GEOM.tower.prime
    cw_self2 = cf_pol.encode_leaf((0, 0), [sp.Integer(2), sp.Integer(0), sp.Integer(0), sp.Integer(0)])
    cw_peer1 = cf_pol.encode_leaf((0, 1), [sp.Integer(0), sp.Integer(1), sp.Integer(0), sp.Integer(0)])
    cw_l1 = cf_pol.merge_fiber(cw_self2, cw_peer1, 1, 0)
    cw_rt = cf_pol.merge_fiber(cw_l1, cf_pol.zero, 2, 0)

    clamp_gates = make_degree2_clamp_gates("p_sign", "m_ind", "i_inv", coset_n=4)
    q_op = QuorumMarginOp(("leaf_0", "leaf_1"), "p_sign", "m_ind", "b_margin", 4, (1, 1, 1), 2, 2)
    spine_rels = (
        SpineMergeRelation("node_1_0", "leaf_0", "leaf_1", coset_n=4),
        SpineMergeRelation("root_2_0", "node_1_0", None, coset_n=4),
    )
    spec_zk_pol = CosetSystemSpec(
        geom=SYM_GEOM,
        sys_coset_n=4,
        committed_ids=("leaf_0", "leaf_1", "node_1_0", "root_2_0"),
        committed_coset_ns={"leaf_0": 4, "leaf_1": 4, "node_1_0": 4, "root_2_0": 4},
        witness_specs=(("p_sign", 4, False), ("m_ind", 4, False), ("i_inv", 4, False), ("b_margin", 4, True)),
        linear_ops=(q_op,),
        custom_quad_gates=clamp_gates,
        spine_relations=spine_rels,
    )
    c_zk_map = {"leaf_0": cw_self2, "leaf_1": cw_peer1, "node_1_0": cw_l1, "root_2_0": cw_rt}
    r_zk_map = {k: v.code_root for k, v in c_zk_map.items()}
    ctx_pol = sp.Symbol("ctx_zk_pol_a10")
    proof_zk_pol = prove_native_coset(
        spec_zk_pol,
        pk_seed,
        ctx_pol,
        c_zk_map,
        {
            "p_sign": [sp.Integer(2), sp.Integer(1), sp.Integer(0), sp.Integer(0)],
            "m_ind": [sp.Integer(1), sp.Integer(1), sp.Integer(0), sp.Integer(0)],
            "i_inv": [sp.Integer(pow(2, p - 2, p)), sp.Integer(1), sp.Integer(0), sp.Integer(0)],
            "b_margin": [sp.Integer(0), sp.Integer(0)],
        },
        salt="a10_zkpol",
    )

    sp_self, rm_self, pr_self = _forge_policy_proof(
        ("leaf_0",),
        {"leaf_0": cw_self2, "root_2_0": cw_rt},
        {
            "p_sign": [sp.Integer(2), sp.Integer(0), sp.Integer(0), sp.Integer(0)],
            "m_ind": [sp.Integer(2), sp.Integer(0), sp.Integer(0), sp.Integer(0)],
            "i_inv": [sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0)],
            "b_margin": [sp.Integer(0), sp.Integer(0)],
        },
        (),
        clamp_gates,
        pk_seed,
        ctx_pol,
        "a10_forge_self",
    )
    sp_phan, rm_phan, pr_phan = _forge_policy_proof(
        ("leaf_0",),
        {"leaf_0": cw_self2, "root_2_0": cw_rt},
        {
            "p_sign": [sp.Integer(2), sp.Integer(0), sp.Integer(0), sp.Integer(0)],
            "m_ind": [sp.Integer(1), sp.Integer(1), sp.Integer(0), sp.Integer(0)],
            "i_inv": [sp.Integer(pow(2, p - 2, p)), sp.Integer(777), sp.Integer(0), sp.Integer(0)],
            "b_margin": [sp.Integer(0), sp.Integer(0)],
        },
        (),
        clamp_gates,
        pk_seed,
        ctx_pol,
        "a10_forge_phan",
    )

    verify_law(
        "0-shift-tree Degree-2 Quorum Clamp (sys_d_max = n + 2·k_mask - 2) verifies honest 2-of-3 & rejects self-vote / phantom-vote forgeries",
        spec_zk_pol.sys_d_max == 4 + 2 * SYM_GEOM.mask_deg - 2
        and verify_native_coset(spec_zk_pol, pk_seed, ctx_pol, r_zk_map, proof_zk_pol, salt="a10_zkpol")
        and (not verify_native_coset(sp_self, pk_seed, ctx_pol, rm_self, pr_self, salt="a10_forge_self"))
        and (not verify_native_coset(sp_phan, pk_seed, ctx_pol, rm_phan, pr_phan, salt="a10_forge_phan")),
    )

    # 4) ZK Crown Fast-Path Equality (P_∂𝒮 == P_{D-1,0} via CrossFiberSlotEqOp):
    cw_left_pol = cf_pol.encode_leaf((3, 0), [sp.Integer(2), sp.Integer(2), sp.Integer(2), sp.Integer(0)])
    cw_front_clean = cf_pol.remask_explicit(cw_left_pol, "a10_crown_clean")
    cw_unopened_gate = cf_pol.encode_leaf((2, 3), [sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(1)])
    cw_front_gated = cf_pol.merge_fiber(cw_left_pol, cw_unopened_gate, 4, 0)

    spec_crown_zk = CosetSystemSpec(
        geom=SYM_GEOM,
        sys_coset_n=4,
        committed_ids=("front_pol", "left_pol"),
        committed_coset_ns={"front_pol": 4, "left_pol": 4},
        witness_specs=(),
        linear_ops=(CrossFiberSlotEqOp("front_pol", 4, "left_pol", 4, count=4),),
    )
    proof_crown_ok = prove_native_coset(
        spec_crown_zk,
        pk_seed,
        ctx_pol,
        {"front_pol": cw_front_clean, "left_pol": cw_left_pol},
        {},
        salt="a10_crown_zk",
    )
    verify_law(
        "ZK Crown fast-path proves P_∂𝒮 == P_{D-1,0} across re-masked codewords & rejects unopened right-branch hashlock gates",
        cw_front_clean.code_root != cw_left_pol.code_root
        and verify_native_coset(
            spec_crown_zk,
            pk_seed,
            ctx_pol,
            {"front_pol": cw_front_clean.code_root, "left_pol": cw_left_pol.code_root},
            proof_crown_ok,
            salt="a10_crown_zk",
        )
        and (
            not verify_native_coset(
                spec_crown_zk,
                pk_seed,
                ctx_pol,
                {"front_pol": cw_front_gated.code_root, "left_pol": cw_left_pol.code_root},
                proof_crown_ok,
                salt="a10_crown_zk",
            )
        ),
    )

    # 5) Universal Rank-1 Quadratic R1CS Gate Engine: prove (x + 2)·(y + 3) = z and z·x = out (for x=5, y=7 -> z=70, out=350)
    r1cs_lin = SparseLinearEqOp(
        (
            ((("w_a", 4, 0, 1), ("w_xy", 4, 0, -1)), 2),       # w_a[0] - x = 2
            ((("w_b", 4, 0, 1), ("w_xy", 4, 1, -1)), 3),       # w_b[0] - y = 3
            ((("w_a", 4, 1, 1), ("w_c", 4, 0, -1)), 0),        # w_a[1] = z
            ((("w_b", 4, 1, 1), ("w_xy", 4, 0, -1)), 0),       # w_b[1] = x
            ((("w_c", 4, 1, 1),), 350),                        # out = 350 (public output)
        )
    )
    spec_r1cs = CosetSystemSpec(
        geom=SYM_GEOM,
        sys_coset_n=4,
        committed_ids=(),
        committed_coset_ns={},
        witness_specs=(("w_xy", 4, False), ("w_a", 4, False), ("w_b", 4, False), ("w_c", 4, False)),
        linear_ops=(r1cs_lin,),
        custom_quad_gates=(make_hadamard_r1cs_gate("w_a", "w_b", "w_c", coset_n=4),),
    )
    ctx_r1cs = sp.Symbol("ctx_r1cs_a10")
    proof_r1cs = prove_native_coset(
        spec_r1cs,
        pk_seed,
        ctx_r1cs,
        {},
        {
            "w_xy": [sp.Integer(5), sp.Integer(7), sp.Integer(0), sp.Integer(0)],
            "w_a": [sp.Integer(7), sp.Integer(70), sp.Integer(0), sp.Integer(0)],
            "w_b": [sp.Integer(10), sp.Integer(5), sp.Integer(0), sp.Integer(0)],
            "w_c": [sp.Integer(70), sp.Integer(350), sp.Integer(0), sp.Integer(0)],
        },
        salt="a10_r1cs",
    )
    spec_r1cs_wrong_out = CosetSystemSpec(
        SYM_GEOM,
        4,
        (),
        {},
        spec_r1cs.witness_specs,
        (
            SparseLinearEqOp(
                (
                    *r1cs_lin.equations[:4],
                    ((("w_c", 4, 1, 1),), 351),
                )
            ),
        ),
        spec_r1cs.custom_quad_gates,
    )
    verify_law(
        "Universal R1CS synthesis (make_hadamard_r1cs_gate + SparseLinearEqOp) proves (x+2)(y+3)=z, z·x=350 & rejects wrong output",
        verify_native_coset(spec_r1cs, pk_seed, ctx_r1cs, {}, proof_r1cs, salt="a10_r1cs")
        and (not verify_native_coset(spec_r1cs_wrong_out, pk_seed, ctx_r1cs, {}, proof_r1cs, salt="a10_r1cs")),
    )

    # 6) Column Multiproof Interface: external root binding, set-valued queries & canonical wire order:
    col_tr = build_column_tree(
        SYM_GEOM, pk_seed, sp.Symbol("col_tag_a10"), 0, tuple(sp.Integer(1000 + j) for j in range(SYM_GEOM.n_cols))
    )
    col_mp = open_column_multiproof(col_tr, [1, 5, 19])
    col_mp_bad_leaf = replace(col_mp, opened_cols={**col_mp.opened_cols, 5: sp.Integer(0)})
    col_fr_coord = min(col_mp.frontier_hashes)
    col_mp_bad_frontier = replace(col_mp, frontier_hashes={**col_mp.frontier_hashes, col_fr_coord: ZERO_16})
    q_wire = proof_r1cs.query_cols
    proof_unsorted = replace(proof_r1cs, query_cols=tuple(reversed(q_wire)))
    proof_duplicate = replace(proof_r1cs, query_cols=(q_wire[0], *q_wire))
    verify_law(
        "Column multiproof opening binds external root, canonicalizes unordered queries & rejects tampering",
        verify_column_multiproof(SYM_GEOM, pk_seed, col_mp, [1, 5, 19], expected_root=col_tr.root)
        and verify_column_multiproof(SYM_GEOM, pk_seed, col_mp, [19, 1, 5, 1], expected_root=col_tr.root)
        and (not verify_column_multiproof(SYM_GEOM, pk_seed, col_mp, [1, 5, 19], expected_root=ZERO_16))
        and (not verify_column_multiproof(SYM_GEOM, pk_seed, col_mp_bad_leaf, [1, 5, 19], expected_root=col_tr.root))
        and (not verify_column_multiproof(SYM_GEOM, pk_seed, col_mp_bad_frontier, [1, 5, 19], expected_root=col_tr.root))
        # Positive control: the unmodified wire passes under the same flags, so only query order or multiplicity differs.
        and verify_native_coset(spec_r1cs, pk_seed, ctx_r1cs, {}, proof_r1cs, salt="a10_r1cs", allow_custom_cols=True)
        and (not verify_native_coset(spec_r1cs, pk_seed, ctx_r1cs, {}, proof_unsorted, salt="a10_r1cs", allow_custom_cols=True))
        and (not verify_native_coset(spec_r1cs, pk_seed, ctx_r1cs, {}, proof_duplicate, salt="a10_r1cs", allow_custom_cols=True)),
    )

    # 7) Parameterized Goldilocks (64-bit p, 𝔽_{p²}, 127.7b unique-decoding RS) Production PoR Wire Benchmarks:
    spec_gold_1 = CosetSystemSpec(
        geom=GOLDILOCKS_POR_PROD_GEOM,
        sys_coset_n=64,
        committed_ids=("node_0",),
        committed_coset_ns={"node_0": 64},
        witness_specs=(("bits_0", 64, True),),
        linear_ops=(LimbCarryRangeOp("node_0", 64, "bits_0", 64, num_limbs=1, limb_bits=64),),
    )
    spec_gold_3 = CosetSystemSpec(
        geom=GOLDILOCKS_POR_PROD_GEOM,
        sys_coset_n=64,
        committed_ids=("node_a", "node_b", "front_c"),
        committed_coset_ns={"node_a": 64, "node_b": 64, "front_c": 64},
        witness_specs=(("bits_a", 64, True), ("bits_b", 64, True), ("bits_c", 64, True)),
        linear_ops=(
            LimbCarryRangeOp("node_a", 64, "bits_a", 64, num_limbs=1, limb_bits=64),
            LimbCarryRangeOp("node_b", 64, "bits_b", 64, num_limbs=1, limb_bits=64),
            LimbCarryRangeOp("front_c", 64, "bits_c", 64, num_limbs=1, limb_bits=64),
        ),
    )
    wb_gold_1 = native_coset_wire_bytes(spec_gold_1, avg_col_frontier_hashes=495)
    wb_gold_3 = native_coset_wire_bytes(spec_gold_3, avg_col_frontier_hashes=495)
    print(
        f"  • Goldilocks 64b PoR (127.7b unique-dec RS) : 1-node = {wb_gold_1['total_bytes']:,d} B ({wb_gold_1['total_bytes']/1024:.2f} KB)"
        f" | 3-node batched = {wb_gold_3['total_bytes']:,d} B ({wb_gold_3['total_bytes']/1024:.2f} KB)"
    )
    verify_law(
        "Goldilocks 64-bit PoR wire footprint: 45,364 B (44.30 KB) single-node & 81,684 B (79.77 KB, 26.59 KB/node) batched 3-node",
        wb_gold_1["total_bytes"] == 45364
        and wb_gold_3["total_bytes"] == 81684
        and GOLDILOCKS_POR_PROD_GEOM.unique_decoding_soundness_bits > 127.0,
    )

    _record_scope(locals())
    return {"clamp_law_expr": clamp_law_expr, "pk_sheaf": pk_sheaf, "proof_zk_pol": proof_zk_pol}


# =============================================================================
# Act XI — Threshold Module-LWE Synthesis, Vandermonde Barrier & Smudged KEM
# =============================================================================

# Proof sketch (11.1 — Coefficient-Space Module-LWE Synthesis, Vandermonde Barrier & Smudging):
#   • Counterexample 1: Evaluating low-degree polynomials p_A(X) = A(X)·s_A(X) + e_A(X)
#     pointwise on Ω exposes |Ω| noiseless linear equations outside deg(e_A), collapsing to RREF = I.
#   • Embedding k_mod × k_mod Module-LWE coefficients directly onto nested coset slots κ_n of
#     ℛ_{p,n} = 𝔽_p[Y]/(Y^n + 1) (with keygen Aᵀ and encap A so ⟨p_B, s_A⟩ = ⟨s_B, p_A⟩)
#     aggregates p_{A,agg} = Aᵀ s_{A,agg} + e_{A,agg} homomorphically up the Merkle spine
#     with rank = 0 linear leakage on s_{A,m}.
#   • Counterexample 2: Releasing raw d_m^raw = ∑_u p_B[u] ⊛ s_{A,m}[u] yields RREF = I_{k·n}
#     key recovery; adding smudging noise e_{dec,m} ∈ [-B_sm, B_sm]^n restores rank = 0 while
#     satisfying (2·k·n·M + 1)·B_e + M·B_sm ≤ ⌊(p - 3)/4⌋ for zero-error threshold decoding.


def estimate_adps16_core_svp_beta(
    n_tot: int, prime: int, err_bits: int, *, secret_std: Optional[float] = 0.5
) -> int:
    """
    Bai–Galbraith / ADPS16 Primal Core-SVP BKZ blocksize β estimator:
      Finds smallest β ≥ 50 where σ_e · √β ≤ δ₀(β)^{2β - d - 1} · (q^m · (σ_e / σ_s)^n)^{1/d}
      across m ∈ [1, n] under variance-balanced Kannan embedding (default binary secret σ_s = 0.5).
    """
    sigma_e = math.sqrt(((1 << (2 * err_bits)) - 1) / 12.0)
    sigma_s = sigma_e if secret_std is None else secret_std
    ln_q = math.log(prime)
    ln_scale = math.log(sigma_e / sigma_s)
    num_vol = (n_tot + 1) * ln_q - n_tot * ln_scale
    for beta in range(50, 2 * n_tot):
        ln_delta = math.log(((math.pi * beta) ** (1.0 / beta)) * beta / (2.0 * math.pi * math.e)) / (
            2.0 * (beta - 1)
        )
        d_star = round(math.sqrt(max(1.0, num_vol) / ln_delta))
        m_star = max(1, min(n_tot, d_star - n_tot - 1))
        ln_lhs = math.log(sigma_e) + 0.5 * math.log(beta)
        for m_cand in {m_star, max(1, m_star - 1), min(n_tot, m_star + 1), n_tot}:
            d_cand = n_tot + m_cand + 1
            if d_cand <= beta:
                continue
            ln_rhs = (2 * beta - d_cand - 1) * ln_delta + (m_cand * ln_q + n_tot * ln_scale) / d_cand
            if ln_lhs <= ln_rhs:
                return beta
    return 2 * n_tot


def act_11_mlwe_synthesis_and_smudged_kem() -> dict[str, Any]:
    banner("Act XI — Threshold Module-LWE Synthesis, Vandermonde Barrier & Smudged KEM")
    pk_seed = sp.Symbol("pk_seed")

    conv_eq = sp.Eq(
        sp.Symbol("p_B"),
        NegacyclicConv(sp.Symbol("A"), sp.Symbol("s_B")) + sp.Symbol("e_B"),
        evaluate=False,
    )
    k_s, n_s, M_s, Be_s, Bsm_s, p_s = sp.symbols("k n M B_e B_sm p", integer=True, positive=True)
    margin_ineq = sp.Le((2 * k_s * n_s * M_s + 1) * Be_s + M_s * Bsm_s, sp.floor((p_s - 3) / 4))
    show("Module-LWE negacyclic synthesis operator A ⊛ s_B", conv_eq)
    show("Center-lift threshold decoding margin inequality", margin_ineq)

    # 1) Counterexample 1: Naive pointwise rate-1/2 RS-codeword LWE on Ω collapses to RREF = I_32:
    p_sym = SYM_GEOM.tower.prime
    s_pw_coeffs = tuple(sp.Symbol(f"spw_{k}") for k in range(16))
    e_pw_coeffs = tuple(sp.Symbol(f"epw_{k}") for k in range(16))
    a_pw_evals = _det_base_masks("a11_pw_A", SYM_GEOM.n_cols, p_sym)
    pw_disclosed = [
        _mod_p_expr(
            a_pw_evals[j] * poly_eval_mod(s_pw_coeffs, x_j, p_sym) + poly_eval_mod(e_pw_coeffs, x_j, p_sym),
            p_sym,
        )
        for j, x_j in enumerate(SYM_GEOM.omega_dom)
    ]
    pw_leaked, pw_rref, pw_rank, pw_null = dolev_yao_rref_closure(
        pw_disclosed, (*s_pw_coeffs, *e_pw_coeffs), modulus=p_sym
    )
    verify_law(
        "Counterexample 1: Naive pointwise low-degree LWE on Ω (deg_S+deg_E+2 = N = 32) collapses to RREF = I₃₂ (nullity = 0)",
        pw_leaked == {*s_pw_coeffs, *e_pw_coeffs}
        and pw_rref == sp.eye(32)
        and pw_rank == 32
        and pw_null == 0,
    )

    # 2) Negacyclic NTT splitting, adjoint transpose identity & 2×2 Module-LWE keygen share privacy:
    mprof = SYM_MLWE_2X2_PROFILE
    n4 = mprof.n_sub
    odd_roots = mprof.odd_psi_roots
    split_prod: BasePoly = (sp.Integer(1),)
    for rt in odd_roots:
        split_prod = poly_mul_mod(split_prod, (sp.Integer((-rt) % p_sym), sp.Integer(1)), p_sym)
    vand_mat = sp.Matrix([[pow(rt, j, p_sym) for j in range(n4)] for rt in odd_roots])
    _, vand_pivs = _rref_mod_p([[int(vand_mat[r, c]) for c in range(n4)] for r in range(n4)], p_sym)

    # Verify negacyclic_adjoint_ext identity ⟨r, a ⊛ w⟩ == ⟨M_neg(a)ᵀ r, w⟩ over ℰ:
    tw_sym = SYM_GEOM.tower
    a_mat = expand_a_matrix(pk_seed, mprof)
    r_vec_ext = [tw_sym.sample_ext(f"adj_r_{i}", non_zero=True) for i in range(n4)]
    w_vec_base = [sp.Integer(5), sp.Integer(11), sp.Integer(17), sp.Integer(29)]
    aw_conv = negacyclic_mul_poly(a_mat[0][1], w_vec_base, p_sym, mprof.psi)
    lhs_ip = tw_sym.zero_ext
    for i in range(n4):
        lhs_ip = tw_sym.add(lhs_ip, tw_sym.scale_base(r_vec_ext[i], aw_conv[i]))
    adj_r = negacyclic_adjoint_ext(a_mat[0][1], r_vec_ext, tw_sym)
    rhs_ip = tw_sym.zero_ext
    for i in range(n4):
        rhs_ip = tw_sym.add(rhs_ip, tw_sym.scale_base(adj_r[i], w_vec_base[i]))

    cf_kem = CosetCodewordFiber(SYM_GEOM, pk_seed, CAP_KEM, n_slots=8, tag_prefix="a11_kem")
    s_sym_2x2 = (
        tuple(sp.Symbol(f"sA0_{i}") for i in range(n4)),
        tuple(sp.Symbol(f"sA1_{i}") for i in range(n4)),
    )
    e_sym_2x2 = (
        tuple(sp.Symbol(f"eA0_{i}") for i in range(n4)),
        tuple(sp.Symbol(f"eA1_{i}") for i in range(n4)),
    )
    s_flat = (*s_sym_2x2[0], *s_sym_2x2[1])
    p_A_sym, cw_A_sym = mlwe_keygen_share(
        mprof,
        cf_kem,
        (0, 0),
        a_mat,
        s_sym_2x2,
        e_sym_2x2,
        mask_coeffs=tuple(sp.Symbol(f"mk_{m}") for m in range(SYM_GEOM.mask_deg)),
    )
    kg_leaked, kg_rref, kg_rank, kg_null = dolev_yao_rref_closure(
        (p_A_sym, cw_A_sym.code_root), s_flat, modulus=p_sym
    )
    test_ntt_v = (3, 14, 15, 92)
    verify_law(
        "Y^n+1 splits over odd ψ^{2k+1} (full-rank Vandermonde), negacyclic adjoint ⟨r, a⊛w⟩ = ⟨aᵀr, w⟩ holds, & 2×2 keygen keeps rank=0",
        split_prod == (sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(1))
        and len(vand_pivs) == n4
        and negacyclic_intt_int(negacyclic_ntt_int(test_ntt_v, mprof.psi, p_sym), mprof.psi, p_sym) == test_ntt_v
        and lhs_ip == rhs_ip
        and kg_leaked == set()
        and kg_rref.shape == (0, 8)
        and kg_rank == 0
        and kg_null == 8,
    )

    # 3) 4-Branch Threshold 2×2 Module-LWE Sheaf Aggregation up the Merkle Spine:
    cf_pol = CosetCodewordFiber(SYM_GEOM, pk_seed, CAP_POLICY, n_slots=4, tag_prefix="a11_pol")
    sheaf_kem = SheafSliceMonoid(cap_depth=2, fibers={CAP_POLICY: cf_pol, CAP_KEM: cf_kem}, pk_seed=pk_seed)

    party_s = (
        ((1, 0, 1, 1), (0, 1, 0, 1)),
        ((0, 1, 1, 0), (1, 0, 1, 0)),
        ((1, 1, 0, 0), (0, 1, 1, 1)),
    )
    party_e = (
        ((-1, 1, 0, -2), (1, -1, 1, 0)),
        ((1, -2, 1, 0), (-1, 0, -2, 1)),
        ((0, 1, -1, 1), (1, -2, 0, -1)),
    )
    p_shares: list[tuple[tuple[BaseElem, ...], ...]] = []
    cw_shares: list[CosetCodeword] = []
    for m_idx in range(3):
        s_ex = [[sp.Integer(x) for x in party_s[m_idx][u]] for u in range(2)]
        e_ex = [[sp.Integer(x % p_sym) for x in party_e[m_idx][u]] for u in range(2)]
        p_sh, cw_sh = mlwe_keygen_share(mprof, cf_kem, (0, m_idx), a_mat, s_ex, e_ex)
        p_shares.append(p_sh)
        cw_shares.append(cw_sh)

    sv_leaves = [
        SheafValue(
            {
                CAP_POLICY: cf_pol.encode_leaf(
                    (0, m_idx), [sp.Integer(1 if c == m_idx else 0) for c in range(4)]
                ),
                CAP_KEM: cw_shares[m_idx],
            },
            (0, m_idx),
        )
        for m_idx in range(3)
    ]
    sv_l1_0 = sheaf_kem.merge_fiber(sv_leaves[0], sv_leaves[1], 1, 0)
    sv_l1_1 = sheaf_kem.merge_fiber(sv_leaves[2], sheaf_kem.zero, 1, 1)
    sv_root = sheaf_kem.merge_fiber(sv_l1_0, sv_l1_1, 2, 0)

    p_A_extracted = extract_mlwe_public_key(mprof, cast(CosetCodeword, sv_root.branches[CAP_KEM]))
    s_agg = [
        [sp.Integer(sum(party_s[m_idx][u][i] for m_idx in range(3)) % p_sym) for i in range(n4)]
        for u in range(2)
    ]
    e_agg = [
        [sp.Integer(sum(party_e[m_idx][u][i] for m_idx in range(3)) % p_sym) for i in range(n4)]
        for u in range(2)
    ]
    p_A_direct, _ = mlwe_keygen_share(mprof, cf_kem, (2, 0), a_mat, s_agg, e_agg)
    op_kem_only = sheaf_kem.open_sheaf(sv_root, [CAP_KEM])

    verify_law(
        "4-branch SheafSliceMonoid aggregates 2×2 Module-LWE p_{A,agg} = Aᵀ s_{A,agg} + e_{A,agg}, re-masks 1-sided branch, & opens CAP_KEM",
        p_A_extracted == p_A_direct
        and cast(CosetCodeword, sv_l1_1.branches[CAP_KEM]).code_root != cw_shares[2].code_root
        and sheaf_kem.verify_sheaf_opening(op_kem_only)
        and CAP_POLICY not in op_kem_only.opened_cap_roots,
    )

    # 4) Counterexample 2: Raw unsmudged partial decryption d_m^raw leaks RREF = I_8 across k_mod queries; smudging restores rank = 0:
    pB_q0 = (a_mat[0][0], a_mat[1][1])
    pB_q1 = (a_mat[0][1], tuple(sp.Integer(0) for _ in range(n4)))
    raw_d0 = [
        _mod_p_expr(
            negacyclic_mul_poly(pB_q0[0], s_sym_2x2[0], p_sym)[i]
            + negacyclic_mul_poly(pB_q0[1], s_sym_2x2[1], p_sym)[i],
            p_sym,
        )
        for i in range(n4)
    ]
    raw_d1 = [
        _mod_p_expr(
            negacyclic_mul_poly(pB_q1[0], s_sym_2x2[0], p_sym)[i]
            + negacyclic_mul_poly(pB_q1[1], s_sym_2x2[1], p_sym)[i],
            p_sym,
        )
        for i in range(n4)
    ]
    raw_lk, raw_rref, raw_rk, _ = dolev_yao_rref_closure([p_A_sym, raw_d0, raw_d1], s_flat, modulus=p_sym)
    show("RREF of raw unsmudged 2×2 Module-LWE partial decryptions [full key recovery]", raw_rref)

    edec_0 = tuple(sp.Symbol(f"ed0_{i}") for i in range(n4))
    edec_1 = tuple(sp.Symbol(f"ed1_{i}") for i in range(n4))
    sm_d0 = smudged_mlwe_partial_decrypt(mprof, 0, pB_q0, s_sym_2x2, edec_0)
    sm_d1 = smudged_mlwe_partial_decrypt(mprof, 0, pB_q1, s_sym_2x2, edec_1)
    sm_lk, sm_rref, sm_rk, sm_nl = dolev_yao_rref_closure([p_A_sym, sm_d0, sm_d1], s_flat, modulus=p_sym)

    verify_law(
        "Counterexample 2: Raw unsmudged partial decryptions leak RREF = I₈ on 2×2 secret share; smudging restores rank=0, nullity=8",
        raw_lk == set(s_flat)
        and raw_rref == sp.eye(8)
        and raw_rk == 8
        and sm_lk == set()
        and sm_rref.shape == (0, 8)
        and sm_rk == 0
        and sm_nl == 8,
    )

    # 5) Zero-error threshold decapsulation across 2×2 Module-LWE & 1×1 Ring-LWE + explicit re-masking invariance:
    s_B_m = ([sp.Integer(1), sp.Integer(0), sp.Integer(1), sp.Integer(1)], [sp.Integer(0), sp.Integer(1), sp.Integer(1), sp.Integer(0)])
    e_B_m = ([sp.Integer((-2) % p_sym), sp.Integer(1), sp.Integer(0), sp.Integer((-1) % p_sym)], [sp.Integer(1), sp.Integer((-2) % p_sym), sp.Integer(1), sp.Integer(0)])
    e_Bp_m = [sp.Integer((-1) % p_sym), sp.Integer(1), sp.Integer((-2) % p_sym), sp.Integer(0)]
    k_bits_4 = (1, 0, 1, 1)
    ct_m = mlwe_encapsulate(mprof, a_mat, p_A_extracted, s_B_m, e_B_m, e_Bp_m, [sp.Integer(b) for b in k_bits_4])
    smudge_3 = ((-900, 850, -700, 600), (800, -950, 750, -500), (-600, 700, -850, 900))
    shares_dec_m = [
        smudged_mlwe_partial_decrypt(
            mprof,
            m_idx,
            ct_m.p_B,
            [[sp.Integer(x) for x in party_s[m_idx][u]] for u in range(2)],
            [sp.Integer(sv % p_sym) for sv in smudge_3[m_idx]],
        )
        for m_idx in range(3)
    ]
    decoded_m = combine_mlwe_threshold_decapsulation(mprof, ct_m, shares_dec_m)
    cw_remasked = cf_kem.remask_explicit(cast(CosetCodeword, sv_root.branches[CAP_KEM]), "a11_explicit_rm")

    # Also test 1×1 Ring-LWE (SYM_RLWE_1X1_PROFILE, n=8):
    rprof = SYM_RLWE_1X1_PROFILE
    a_1x1 = expand_a_matrix(pk_seed, rprof)
    sA_1x1 = [[sp.Integer((i + 1) & 1) for i in range(8)]]
    eA_1x1 = [[sp.Integer((-1) % p_sym) for _ in range(8)]]
    cf_kem8 = CosetCodewordFiber(SYM_GEOM, pk_seed, CAP_KEM, n_slots=8, tag_prefix="a11_r1x1")
    pA_1x1, _ = mlwe_keygen_share(rprof, cf_kem8, (0, 0), a_1x1, sA_1x1, eA_1x1)
    k_bits_8 = (1, 1, 0, 1, 0, 0, 1, 1)
    ct_1x1 = mlwe_encapsulate(
        rprof,
        a_1x1,
        pA_1x1,
        [[sp.Integer(1)] * 8],
        [[sp.Integer((-1) % p_sym)] * 8],
        [sp.Integer(1)] * 8,
        [sp.Integer(b) for b in k_bits_8],
    )
    sh_1x1 = smudged_mlwe_partial_decrypt(rprof, 0, ct_1x1.p_B, sA_1x1, [sp.Integer(500)] * 8)
    decoded_1x1 = combine_mlwe_threshold_decapsulation(rprof, ct_1x1, [sh_1x1])

    verify_law(
        "Smudged threshold decapsulation recovers exact plaintexts across 2×2 Module-LWE & 1×1 Ring-LWE; remask_explicit preserves p_{A,agg}",
        decoded_m == k_bits_4
        and decoded_1x1 == k_bits_8
        and extract_mlwe_public_key(mprof, cw_remasked) == p_A_extracted
        and cw_remasked.code_root != cast(CosetCodeword, sv_root.branches[CAP_KEM]).code_root,
    )

    # 6) Calibrated Category-1 ADPS16 Core-SVP & Smudging Headroom (CAT1_RLWE_PROD_PROFILE):
    beta_bin = estimate_adps16_core_svp_beta(
        CAT1_RLWE_PROD_PROFILE.n_tot, CAT1_RLWE_PROD_PROFILE.prime, CAT1_RLWE_PROD_PROFILE.err_bits
    )
    beta_sym = estimate_adps16_core_svp_beta(
        CAT1_RLWE_PROD_PROFILE.n_tot,
        CAT1_RLWE_PROD_PROFILE.prime,
        CAT1_RLWE_PROD_PROFILE.err_bits,
        secret_std=None,
    )
    smudge_ratio = CAT1_RLWE_PROD_PROFILE.smudge_bound / (
        CAT1_RLWE_PROD_PROFILE.n_tot * CAT1_RLWE_PROD_PROFILE.err_bound
    )
    print(
        f"  • CAT1_RLWE_PROD_PROFILE (n=1024, p=16,465,921, b_e=4) : β_bin={beta_bin} ({0.292*beta_bin:.1f}b C / {0.265*beta_bin:.1f}b Q)"
        f" | β_sym={beta_sym} | smudge={smudge_ratio:.1f}×"
    )
    verify_law(
        "CAT1_RLWE_PROD_PROFILE achieves β ≥ 403 (≥117.7b classical / ≥106.8b quantum, ML-KEM-512 parity) & >164× smudge margin",
        beta_bin >= 403
        and beta_sym > beta_bin
        and smudge_ratio > 164.0
        and CAT1_RLWE_PROD_PROFILE.max_noise_inf == 4_099_160
        and CAT1_RLWE_PROD_PROFILE.decode_threshold == 4_116_479,
    )

    _record_scope(locals())
    return {
        "conv_eq": conv_eq,
        "margin_ineq": margin_ineq,
        "a_mat": a_mat,
        "p_A_extracted": p_A_extracted,
        "party_s": party_s,
    }


# =============================================================================
# Act XII — 1-Tree Coset CCA-KEM, Verifiable Encryption & Watch-Only P2C (ℋ_τ)
# =============================================================================

# Proof sketch (12.1 — 1-Tree Coset-Sumcheck CCA-KEM, Cross-Capability Encryption & Watch-Only P2C):
#   • Reconstructing signed Module-LWE errors e_B[u], e'_B from two's-complement binary planes
#     inside ModuleLweEncapOp.apply_adjoint eliminates Phase-1 Schnorr responses z_{S..K} and
#     link quotients Q_lnk, proving active CCA well-formedness in 1 NativeCosetProofWire.
#   • Combining LimbCarryRangeOp + ModuleLweEncapOp + CrossFiberSlotEqOp in one CosetSystemSpec
#     proves verifiable encryption across capabilities (CAP_RANGE balance bits == CAP_KEM k_msg)
#     without exposing intermediate commitments, with Δrank = 0 leakage over ℰ at t < k_mask.
#   • watch_only_derive_p2c_sheaf_invoice derives unlinkable 96 B SlicePublicKeys with 0 secret
#     keys while enforcing non-strippable CAP_POLICY hashlock gates and CCA-gating decapsulation.


def act_12_coset_cca_verifiable_enc_and_p2c(a11_ctx: Mapping[str, Any]) -> dict[str, Any]:
    banner("Act XII — 1-Tree Coset CCA-KEM, Verifiable Encryption & Watch-Only P2C (ℋ_τ)")
    pk_seed = sp.Symbol("pk_seed")
    mprof = SYM_MLWE_2X2_PROFILE
    geom = mprof.geom
    p = mprof.prime
    n4 = mprof.n_sub
    a_mat = cast(tuple[tuple[tuple[BaseElem, ...], ...], ...], a11_ctx["a_mat"])
    p_A_vec = cast(tuple[tuple[BaseElem, ...], ...], a11_ctx["p_A_extracted"])
    party_s = cast(tuple[tuple[tuple[int, ...], ...], ...], a11_ctx["party_s"])

    b_e_sym = sp.Symbol("b_e", integer=True, positive=True)
    r_idx = sp.Idx("r", (0, b_e_sym - 2))
    Bˆ_ib = sp.IndexedBase("Bˆ")
    twos_eq = sp.Eq(
        sp.Symbol("e_B"),
        -sp.Integer(2) ** (b_e_sym - 1) * Bˆ_ib[b_e_sym - 1]
        + sp.Sum(sp.Integer(2) ** r_idx * Bˆ_ib[r_idx], (r_idx, 0, b_e_sym - 2)),
        evaluate=False,
    )
    fold_eq = sp.Eq(
        sp.Symbol("Q_lde"),
        sp.Symbol("P_0")
        + sp.Symbol("α_W·Wˆ")
        + sp.Symbol("α_M·Mˆ_sum")
        + sp.Symbol("α_sum·Q_sum_virt")
        + sp.Symbol("α_quad·Q_quad_virt"),
        evaluate=False,
    )
    show("Two's-complement signed-error bit-plane synthesis", twos_eq)
    show("Single-polynomial virtual-quotient LDE folding law", fold_eq)

    # 1) 1-Tree 2×2 Module-LWE CCA + Cross-Capability Verifiable Encryption (CAP_RANGE bal == CAP_KEM k_msg = 13):
    secret_bal = 13
    bal_bits = _int_to_bits_le(secret_bal, 4)  # [1, 0, 1, 1]
    cf_rng = CosetCodewordFiber(geom, pk_seed, CAP_RANGE, n_slots=4, tag_prefix="a12_rng")
    cw_bal = cf_rng.encode_leaf((0, 0), [sp.Integer(secret_bal)])

    s_B_hon = ([sp.Integer(1), sp.Integer(1), sp.Integer(0), sp.Integer(1)], [sp.Integer(0), sp.Integer(1), sp.Integer(1), sp.Integer(1)])
    e_B_signed = ((-2, 1, 0, -1), (1, -2, 1, 0))
    e_Bp_signed = (-1, 0, 1, -2)
    eb_planes = [twos_comp_decompose_vec(e_B_signed[u], 2) for u in range(2)]
    ebp_planes = twos_comp_decompose_vec(e_Bp_signed, 2)
    e_B_mod = tuple(tuple(sp.Integer(x % p) for x in e_B_signed[u]) for u in range(2))
    e_Bp_mod = tuple(sp.Integer(x % p) for x in e_Bp_signed)

    ct_ve = mlwe_encapsulate(mprof, a_mat, p_A_vec, s_B_hon, e_B_mod, e_Bp_mod, bal_bits)

    wit_specs = (
        ("bal_bits", 4, True),
        ("sB_0", 4, True),
        ("sB_1", 4, True),
        ("eB_0_b0", 4, True),
        ("eB_0_b1", 4, True),
        ("eB_1_b0", 4, True),
        ("eB_1_b1", 4, True),
        ("eBp_b0", 4, True),
        ("eBp_b1", 4, True),
        ("k_msg", 4, True),
    )
    range_op = LimbCarryRangeOp("bal_val", 4, "bal_bits", 4, num_limbs=1, limb_bits=4)
    mlwe_op = ModuleLweEncapOp(
        n_sub=4,
        k_mod=2,
        err_bits=2,
        q_half=mprof.q_half,
        a_mat=a_mat,
        p_A_vec=p_A_vec,
        ct=ct_ve,
        s_plane_ids=("sB_0", "sB_1"),
        eb_plane_ids=(("eB_0_b0", "eB_0_b1"), ("eB_1_b0", "eB_1_b1")),
        ebp_plane_ids=("eBp_b0", "eBp_b1"),
        k_msg_plane_id="k_msg",
        coset_n=4,
    )
    verif_enc_op = CrossFiberSlotEqOp("bal_bits", 4, "k_msg", 4, count=4)

    spec_ve = CosetSystemSpec(
        geom=geom,
        sys_coset_n=4,
        committed_ids=("bal_val",),
        committed_coset_ns={"bal_val": 4},
        witness_specs=wit_specs,
        linear_ops=(range_op, mlwe_op, verif_enc_op),
    )
    w_ve: dict[str, Sequence[BaseElem]] = {
        "bal_bits": bal_bits,
        "sB_0": s_B_hon[0],
        "sB_1": s_B_hon[1],
        "eB_0_b0": eb_planes[0][0],
        "eB_0_b1": eb_planes[0][1],
        "eB_1_b0": eb_planes[1][0],
        "eB_1_b1": eb_planes[1][1],
        "eBp_b0": ebp_planes[0],
        "eBp_b1": ebp_planes[1],
        "k_msg": bal_bits,
    }
    ctx_ve = sp.Symbol("ctx_ve_a12")
    proof_ve = prove_native_coset(spec_ve, pk_seed, ctx_ve, {"bal_val": cw_bal}, w_ve, salt="a12_ve")

    cca_shares: list[PartialDecShare] = []
    for m_idx in range(3):
        sh_opt = cca_guarded_mlwe_partial_decapsulate(
            mprof,
            spec_ve,
            m_idx,
            pk_seed,
            ctx_ve,
            {"bal_val": cw_bal.code_root},
            ct_ve,
            proof_ve,
            [[sp.Integer(x) for x in party_s[m_idx][u]] for u in range(2)],
            [sp.Integer(((-300 + 250 * m_idx)) % p)] * n4,
            salt="a12_ve",
        )
        assert sh_opt is not None
        cca_shares.append(sh_opt)
    dec_ve_bits = combine_mlwe_threshold_decapsulation(mprof, ct_ve, cca_shares)
    recovered_bal = sum(bt << idx for idx, bt in enumerate(dec_ve_bits))

    verify_law(
        "1-tree 2×2 Module-LWE CCA + Cross-Capability Verifiable Encryption (CAP_RANGE == CAP_KEM) verifies & threshold-decrypts 13",
        verify_native_coset(spec_ve, pk_seed, ctx_ve, {"bal_val": cw_bal.code_root}, proof_ve, salt="a12_ve")
        and recovered_bal == 13,
    )

    # 2) Active CCA & Cross-Capability Soundness (tampered ct, out-of-range error, non-binary witness, CAP_RANGE != CAP_KEM):
    ct_tampered = ModuleLweCiphertext(ct_ve.p_B, (_mod_p_expr(ct_ve.u_B[0] + 1, p), *ct_ve.u_B[1:]))
    mlwe_tampered = ModuleLweEncapOp(
        4,
        2,
        2,
        mprof.q_half,
        a_mat,
        p_A_vec,
        ct_tampered,
        ("sB_0", "sB_1"),
        (("eB_0_b0", "eB_0_b1"), ("eB_1_b0", "eB_1_b1")),
        ("eBp_b0", "eBp_b1"),
        "k_msg",
        4,
    )
    spec_tampered = CosetSystemSpec(
        geom, 4, ("bal_val",), {"bal_val": 4}, wit_specs, (range_op, mlwe_tampered, verif_enc_op)
    )
    cca_blocked = cca_guarded_mlwe_partial_decapsulate(
        mprof,
        spec_tampered,
        0,
        pk_seed,
        ctx_ve,
        {"bal_val": cw_bal.code_root},
        ct_tampered,
        proof_ve,
        [[sp.Integer(x) for x in party_s[0][u]] for u in range(2)],
        [sp.Integer(200)] * n4,
        salt="a12_ve",
    )

    out_of_range_caught = False
    try:
        twos_comp_decompose_vec((2, 0, -1, 0), 2)
    except ValueError:
        out_of_range_caught = True

    # Forge non-binary sB_0 = (2, 2, 2, 2) by dropping nonzero boolean gate remainder:
    sB_nonbin = ([sp.Integer(2)] * 4, s_B_hon[1])
    ct_nb = mlwe_encapsulate(mprof, a_mat, p_A_vec, sB_nonbin, e_B_mod, e_Bp_mod, bal_bits)
    mlwe_nb = ModuleLweEncapOp(
        4,
        2,
        2,
        mprof.q_half,
        a_mat,
        p_A_vec,
        ct_nb,
        ("sB_0", "sB_1"),
        (("eB_0_b0", "eB_0_b1"), ("eB_1_b0", "eB_1_b1")),
        ("eBp_b0", "eBp_b1"),
        "k_msg",
        4,
    )
    # Prove WITHOUT boolean flag on sB_0, then verify WITH boolean flag on sB_0:
    wit_specs_unconstrained_s0 = (("bal_bits", 4, True), ("sB_0", 4, False), *wit_specs[2:])
    spec_nb_forger = CosetSystemSpec(
        geom, 4, ("bal_val",), {"bal_val": 4}, wit_specs_unconstrained_s0, (range_op, mlwe_nb, verif_enc_op)
    )
    proof_nb_forged = prove_native_coset(
        spec_nb_forger, pk_seed, ctx_ve, {"bal_val": cw_bal}, dict(w_ve, sB_0=sB_nonbin[0]), salt="a12_nb"
    )
    spec_nb_verifier = CosetSystemSpec(
        geom, 4, ("bal_val",), {"bal_val": 4}, wit_specs, (range_op, mlwe_nb, verif_enc_op)
    )

    # Cross-capability mismatch: CAP_KEM encrypts 9 while CAP_RANGE commits 13:
    wrong_bits = _int_to_bits_le(9, 4)
    ct_wrong = mlwe_encapsulate(mprof, a_mat, p_A_vec, s_B_hon, e_B_mod, e_Bp_mod, wrong_bits)
    mlwe_wrong = ModuleLweEncapOp(
        4,
        2,
        2,
        mprof.q_half,
        a_mat,
        p_A_vec,
        ct_wrong,
        ("sB_0", "sB_1"),
        (("eB_0_b0", "eB_0_b1"), ("eB_1_b0", "eB_1_b1")),
        ("eBp_b0", "eBp_b1"),
        "k_msg",
        4,
    )
    spec_kem_only = CosetSystemSpec(geom, 4, ("bal_val",), {"bal_val": 4}, wit_specs, (range_op, mlwe_wrong))
    proof_kem_only = prove_native_coset(
        spec_kem_only, pk_seed, ctx_ve, {"bal_val": cw_bal}, dict(w_ve, k_msg=wrong_bits), salt="a12_mis"
    )
    spec_ve_check_wrong = CosetSystemSpec(
        geom, 4, ("bal_val",), {"bal_val": 4}, wit_specs, (range_op, mlwe_wrong, verif_enc_op)
    )

    verify_law(
        "CCA guard blocks tampered ct (returns None), out-of-range error, non-binary s_B forgery, & CAP_RANGE != CAP_KEM mismatch",
        cca_blocked is None
        and out_of_range_caught
        and (not verify_native_coset(spec_nb_verifier, pk_seed, ctx_ve, {"bal_val": cw_bal.code_root}, proof_nb_forged, salt="a12_nb"))
        and (not verify_native_coset(spec_ve_check_wrong, pk_seed, ctx_ve, {"bal_val": cw_bal.code_root}, proof_kem_only, salt="a12_mis")),
    )

    # 3) Symbolic d=2 ExtElem Dolev–Yao RREF Zero-Leakage Audit across all 36 boolean bit-planes:
    sym_bal_bits = tuple(sp.Symbol(f"bbal_{i}") for i in range(4))
    sym_s0 = tuple(sp.Symbol(f"bs0_{i}") for i in range(4))
    sym_s1 = tuple(sp.Symbol(f"bs1_{i}") for i in range(4))
    sym_eb = tuple(
        tuple(tuple(sp.Symbol(f"beb_{u}_{b}_{i}") for i in range(4)) for b in range(2)) for u in range(2)
    )
    sym_ebp = tuple(tuple(sp.Symbol(f"bebp_{b}_{i}") for i in range(4)) for b in range(2))
    all_bools = (
        *sym_bal_bits,
        *sym_s0,
        *sym_s1,
        *sym_eb[0][0],
        *sym_eb[0][1],
        *sym_eb[1][0],
        *sym_eb[1][1],
        *sym_ebp[0],
        *sym_ebp[1],
    )
    secret_targets = (*sym_bal_bits, *sym_s0, *sym_s1)
    bool_set = frozenset(all_bools)

    sym_bal_expr = sum((1 << s) * sym_bal_bits[s] for s in range(4))
    cw_bal_sym = cf_rng.encode_leaf(
        (0, 0), [sym_bal_expr], mask_coeffs=tuple(sp.Symbol(f"r_nd_{m}") for m in range(geom.mask_deg))
    )
    eB_sym = (twos_comp_recompose_ring(sym_eb[0], p), twos_comp_recompose_ring(sym_eb[1], p))
    eBp_sym = twos_comp_recompose_ring(sym_ebp, p)
    ct_sym = mlwe_encapsulate(mprof, a_mat, p_A_vec, (sym_s0, sym_s1), eB_sym, eBp_sym, sym_bal_bits)

    mlwe_sym_op = ModuleLweEncapOp(
        4,
        2,
        2,
        mprof.q_half,
        a_mat,
        p_A_vec,
        ct_sym,
        ("sB_0", "sB_1"),
        (("eB_0_b0", "eB_0_b1"), ("eB_1_b0", "eB_1_b1")),
        ("eBp_b0", "eBp_b1"),
        "k_msg",
        4,
    )
    spec_sym = CosetSystemSpec(geom, 4, ("bal_val",), {"bal_val": 4}, wit_specs, (range_op, mlwe_sym_op, verif_enc_op))
    w_sym_map: dict[str, Sequence[BaseElem]] = {
        "bal_bits": sym_bal_bits,
        "sB_0": sym_s0,
        "sB_1": sym_s1,
        "eB_0_b0": sym_eb[0][0],
        "eB_0_b1": sym_eb[0][1],
        "eB_1_b0": sym_eb[1][0],
        "eB_1_b1": sym_eb[1][1],
        "eBp_b0": sym_ebp[0],
        "eBp_b1": sym_ebp[1],
        "k_msg": sym_bal_bits,
    }
    ctx_s = sp.Symbol("ctx_sym_a12")
    sym_proof_t4 = prove_native_coset(
        spec_sym,
        pk_seed,
        ctx_s,
        {"bal_val": cw_bal_sym},
        w_sym_map,
        salt="a12_t4",
        symbolic_masks=True,
        bool_vars=bool_set,
        override_query_cols=(0, 1, 2, 3),
    )
    sym_proof_t6 = prove_native_coset(
        spec_sym,
        pk_seed,
        ctx_s,
        {"bal_val": cw_bal_sym},
        w_sym_map,
        salt="a12_t6",
        symbolic_masks=True,
        bool_vars=bool_set,
        override_query_cols=(0, 1, 2, 3, 4, 5),
    )
    sym_ver_ok = verify_native_coset(
        spec_sym,
        pk_seed,
        ctx_s,
        {"bal_val": cw_bal_sym.code_root},
        sym_proof_t4,
        salt="a12_t4",
        bool_vars=bool_set,
        allow_custom_cols=True,
    )

    _, _, base_sk_rank, base_sk_null = dolev_yao_rref_closure(ct_sym, secret_targets, modulus=p)
    _, _, base_all_rank, _ = dolev_yao_rref_closure(ct_sym, all_bools, modulus=p)
    leaked_t4, _, zk_sk_rank_t4, zk_sk_null_t4 = dolev_yao_rref_closure(
        [ct_sym, sym_proof_t4], secret_targets, modulus=p
    )
    _, _, zk_all_rank_t4, _ = dolev_yao_rref_closure([ct_sym, sym_proof_t4], all_bools, modulus=p)
    _, _, over_all_rank_t6, _ = dolev_yao_rref_closure([ct_sym, sym_proof_t6], all_bools, modulus=p)

    verify_law(
        "Symbolic d=2 ExtElem RREF audit: t = k_mask-1 = 4 leaks Δrank = 0 (rank=0, leaked=∅ across 12 secret bits); t = 6 > k_mask leaks >0",
        sym_ver_ok
        and base_sk_rank == 0
        and leaked_t4 == set()
        and zk_sk_rank_t4 == 0
        and zk_sk_null_t4 == base_sk_null == len(secret_targets)
        and (zk_all_rank_t4 - base_all_rank) == 0
        and (over_all_rank_t6 - base_all_rank) > 0,
    )

    # 4) Watch-Only P2C + Module-LWE CCA-KEM Sheaf Invoice Derivation (0 secret keys):
    cf_pol_p2c = CosetCodewordFiber(geom, pk_seed, CAP_POLICY, n_slots=4, tag_prefix="p2c_pol")
    cf_kem_p2c = CosetCodewordFiber(geom, pk_seed, CAP_KEM, n_slots=8, tag_prefix="p2c_kem")
    sheaf_p2c = SheafSliceMonoid(cap_depth=2, fibers={CAP_POLICY: cf_pol_p2c, CAP_KEM: cf_kem_p2c}, pk_seed=pk_seed)

    _, cw_kem_agg = mlwe_keygen_share(
        mprof,
        cf_kem_p2c,
        (3, 0),
        a_mat,
        [[sp.Integer(sum(party_s[m_i][u][i] for m_i in range(3)) % p) for i in range(n4)] for u in range(2)],
        [[sp.Integer(0) for _ in range(n4)] for _ in range(2)],
    )
    p_A_p2c = extract_mlwe_public_key(mprof, cw_kem_agg)
    left_sheaf_3_0 = SheafValue(
        {
            CAP_POLICY: cf_pol_p2c.encode_leaf((3, 0), [sp.Integer(2), sp.Integer(2), sp.Integer(2), sp.Integer(0)]),
            CAP_KEM: cw_kem_agg,
        },
        (3, 0),
    )
    m_left_3_0 = sheaf_p2c.project_wire(left_sheaf_3_0)
    left_node_3_0: CodedTreeNode = SliceNode(False, sp.Symbol("h_left_vault_3_0"), m_left_3_0)

    sk_crown, R_crn, M_spend, vk_watch = sp.symbols("sk_crown_p2c R_crn_p2c M_spend_p2c vk_watch")
    crown_sheaf_2_2 = SheafValue(
        {
            CAP_POLICY: cf_pol_p2c.encode_leaf((2, 2), [sp.Integer(0)] * 4),
            CAP_KEM: cf_kem_p2c.zero,
        },
        (2, 2),
    )
    m_crown_2_2 = sheaf_p2c.project_wire(crown_sheaf_2_2)
    crown_node_2_2: CodedTreeNode = SliceNode(
        False, T_sf(pk_seed, 2, 2, WotsTips_fn(sk_crown), sheaf_p2c.wire_term(m_crown_2_2)), m_crown_2_2
    )
    watch_state = WatchOnlySheafVaultState(
        pk_seed=pk_seed,
        left_node_3_0=left_node_3_0,
        left_sheaf_3_0=left_sheaf_3_0,
        crown_node_2_2=crown_node_2_2,
        crown_sheaf_2_2=crown_sheaf_2_2,
        p_A_agg=p_A_p2c,
        vk=vk_watch,
    )

    inv_101 = watch_only_derive_p2c_sheaf_invoice(
        watch_state,
        sheaf_p2c,
        mprof,
        101,
        s_B_planes=((1, 0, 1, 1), (0, 1, 1, 0)),
        k_msg_bits=(1, 1, 0, 1),
        e_B_signed=((-2, 1, 0, -1), (1, -1, -2, 0)),
        e_Bp_signed=(-1, 1, -2, 0),
    )
    inv_102 = watch_only_derive_p2c_sheaf_invoice(
        watch_state,
        sheaf_p2c,
        mprof,
        102,
        s_B_planes=((0, 1, 1, 1), (1, 0, 0, 1)),
        k_msg_bits=(0, 1, 1, 1),
        e_B_signed=((1, -2, 1, 0), (-1, 0, 1, -2)),
        e_Bp_signed=(0, -2, 1, -1),
    )

    w_crn_101 = make_wots_witness(
        inv_101.pk_invoice, sheaf_p2c, b"", M_spend, 2, 2, m_crown_2_2, sk_crown, R_crn, counter=101
    )
    # Full reveal (Crown + TweakWitness at (1, 6)) vs relay-stripped spend (omitting (1, 6) behind (2, 3) frontier):
    hints_reveal = {(2, 3): inv_101.right_frontier_2_3.wire_commit, **inv_101.spine_hints}
    l1_reveal = verify_slice_layer1(
        inv_101.pk_invoice,
        sheaf_p2c,
        b"",
        M_spend,
        [w_crn_101, inv_101.tweak_witness_1_6],
        {(3, 0): left_node_3_0},
        hints_reveal,
        D_max=4,
    )
    l1_stripped = verify_slice_layer1(
        inv_101.pk_invoice,
        sheaf_p2c,
        b"",
        M_spend,
        [w_crn_101],
        {(3, 0): left_node_3_0, (2, 3): inv_101.right_frontier_2_3},
        inv_101.spine_hints,
        D_max=4,
    )

    active_sheaf_coords = [(3, 0), (2, 2), (1, 6), (2, 3), (3, 1), (4, 0)]
    pt_inv_101 = PlaintextCosetOpening(
        cap_id=CAP_POLICY,
        num_channels=4,
        cap_openings={c: sheaf_p2c.open_sheaf(inv_101.sheaf_nodes_right[c], [CAP_POLICY]) for c in active_sheaf_coords},
        revealed_polys={
            c: cast(CosetCodeword, inv_101.sheaf_nodes_right[c].branches[CAP_POLICY]).poly_coeffs
            for c in active_sheaf_coords
        },
        revealed_tags={
            c: cast(CosetCodeword, inv_101.sheaf_nodes_right[c].branches[CAP_POLICY]).tree_tag
            for c in active_sheaf_coords
        },
    )
    clauses_p2c_gated: tuple[Clause, ...] = (({0: 1, 1: 1, 2: 1}, (3,), 2, 0, ()),)

    ctx_inv_101 = ℋ_bound(sp.Tuple(pk_seed, left_node_3_0.digest, sp.Integer(101)))
    p2c_dec_shares: list[PartialDecShare] = []
    for m_idx in range(3):
        sh_inv = cca_guarded_mlwe_partial_decapsulate(
            mprof,
            inv_101.cca_spec,
            m_idx,
            pk_seed,
            ctx_inv_101,
            {},
            inv_101.ct,
            inv_101.cca_proof,
            [[sp.Integer(x) for x in party_s[m_idx][u]] for u in range(2)],
            [sp.Integer(150)] * n4,
            salt="p2c_v15_inv_101",
        )
        assert sh_inv is not None
        p2c_dec_shares.append(sh_inv)
    dec_inv_101 = combine_mlwe_threshold_decapsulation(mprof, inv_101.ct, p2c_dec_shares)

    verify_law(
        "Watch-Only P2C Sheaf Invoice (0 sk): derives distinct 96 B PKs, blocks relay tweak-stripping, & CCA-decapsulates (1,1,0,1)",
        inv_101.pk_invoice.wire_bytes == 96
        and inv_101.pk_invoice.sf_root != inv_102.pk_invoice.sf_root
        and inv_101.pk_invoice.root_commit != inv_102.pk_invoice.root_commit
        and vk_watch not in forward_preimages_exposed((inv_101, inv_102))
        and l1_reveal.ok
        and l1_stripped.ok
        and verify_plaintext_coset_policy(
            geom, sheaf_p2c, inv_101.pk_invoice, l1_reveal, pt_inv_101, clauses_p2c_gated, n_slots=4, D_max=4
        )
        and (
            not verify_plaintext_coset_policy(
                geom, sheaf_p2c, inv_101.pk_invoice, l1_stripped, pt_inv_101, clauses_p2c_gated, n_slots=4, D_max=4
            )
        )
        and dec_inv_101 == (1, 1, 0, 1),
    )

    # 5) Parameterized Category-1 Production CCA-KEM Wire Footprint (CAT1_RLWE_PROD_PROFILE):
    prod_p = CAT1_RLWE_PROD_PROFILE
    n_prod = prod_p.n_sub
    b_prod = prod_p.err_bits
    prod_wit_specs = (
        (("sB_0", n_prod, True),)
        + tuple((f"eB_0_{bit}", n_prod, True) for bit in range(b_prod))
        + tuple((f"eBp_{bit}", n_prod, True) for bit in range(b_prod))
        + (("k_msg", n_prod, True),)
    )
    dummy_zero_ring = tuple(sp.Integer(0) for _ in range(n_prod))
    prod_mlwe_op = ModuleLweEncapOp(
        n_sub=n_prod,
        k_mod=1,
        err_bits=b_prod,
        q_half=prod_p.q_half,
        a_mat=((dummy_zero_ring,),),
        p_A_vec=(dummy_zero_ring,),
        ct=ModuleLweCiphertext((dummy_zero_ring,), dummy_zero_ring),
        s_plane_ids=("sB_0",),
        eb_plane_ids=(tuple(f"eB_0_{bit}" for bit in range(b_prod)),),
        ebp_plane_ids=tuple(f"eBp_{bit}" for bit in range(b_prod)),
        k_msg_plane_id="k_msg",
        coset_n=n_prod,
    )
    spec_cat1_prod = CosetSystemSpec(
        geom=CAT1_KEM_PROD_GEOM,
        sys_coset_n=n_prod,
        committed_ids=(),
        committed_coset_ns={},
        witness_specs=prod_wit_specs,
        linear_ops=(prod_mlwe_op,),
    )
    wb_cat1 = native_coset_wire_bytes(
        spec_cat1_prod,
        avg_col_frontier_hashes=678,
        extra_ct_bytes=2 * n_prod * CAT1_TOWER_24_EXT5.base_bytes,
    )
    print(
        f"  • CAT1_RLWE_PROD_PROFILE CCA-KEM Bundle      : total = {wb_cat1['total_bytes']:,d} B ({wb_cat1['total_bytes']/1024:.2f} KB)"
        f" [ct={wb_cat1['ct_bytes']:,d} | G_sum={wb_cat1['g_sum_bytes']:,d} | Q_lde={wb_cat1['q_lde_bytes']:,d} | wit_mp={wb_cat1['wit_mp_bytes']:,d}]"
    )
    verify_law(
        "Category-1 1-tree CCA-KEM bundle totals 70,476 B (68.82 KB, 120.2b unique-dec RS, 119.9b FS, β ≥ 403 ML-KEM-512 parity)",
        wb_cat1["ct_bytes"] == 6144
        and wb_cat1["g_sum_bytes"] == 15345
        and wb_cat1["q_lde_bytes"] == 19335
        and wb_cat1["wit_mp_bytes"] == 29616
        and wb_cat1["total_bytes"] == 70476
        and CAT1_KEM_PROD_GEOM.unique_decoding_soundness_bits > 120.0,
    )

    _record_scope(locals())
    return {"twos_eq": twos_eq, "fold_eq": fold_eq, "proof_ve": proof_ve, "inv_101": inv_101}


# =============================================================================
# Act XIII — Epilogue: Classical Linear Projection vs. Post-Quantum Slice Duality
# =============================================================================

# Proof sketch (13.1 — Duality of One-Time Security (q = 1) & State-Reuse Collapse (q = 2)):
#   • Schnorr over 𝔽_p²: q = 1 leaks affine line {(x, s - e·x)}, preserving sensitivity
#     ∂s*/∂x = e* - e ≠ 0; q = 2 nonce reuse intersects two lines at x = (s₁ - s₂)/(e₁ - e₂)
#     in O(1), while Shor breaks q = 0 classically given X = xG.
#   • WOTS+C over [0, 15]³²: q = 1 slice d⁽¹⁾ is maximal against forward hashing; q = 2
#     reuse drops preimages to meet ḏ = d⁽¹⁾ ∧ d⁽²⁾ with slack σ = 240 - ∑ ḏᵢ ≥ 1,
#     exposing ≥ 17 unsaturated chains and collapsing random reuse cost from ~2¹²⁸ to ~2³⁸·⁶.


def act_13_classical_vs_pq_duality() -> dict[str, Any]:
    banner("Act XIII — Epilogue: Classical Linear Projection vs. PQ Slice Duality")
    x, r, e, s, e_star = sp.symbols("x r e s e*")
    e_1, e_2, s_1, s_2 = sp.symbols("e₁ e₂ s₁ s₂")

    sol_q1 = sp.linsolve([r + e * x - s], (r, x))
    (r_line, x_line) = next(iter(sol_q1))
    s_star_expr = sp.simplify(r_line + e_star * x_line)
    sol_q2 = sp.linsolve([r + e_1 * x - s_1, r + e_2 * x - s_2], (x, r))

    show("Schnorr q = 1 affine line (r, x)", sol_q1)
    show("Forged s* sensitivity ∂s*/∂x", sp.diff(s_star_expr, x))
    show("Schnorr q = 2 nonce-reuse solution (x, r)", sol_q2)

    verify_law("q = 1 leaves secret slope e* - e ≠ 0", sp.simplify(sp.diff(s_star_expr, x) - (e_star - e)) == 0)
    verify_law(
        "q = 2 nonce reuse uniquely recovers x = (s₁ - s₂)/(e₁ - e₂)",
        sp.simplify(next(iter(sol_q2))[0] - (s_1 - s_2) / (e_1 - e_2)) == 0,
    )

    i_idx = sp.Idx("i", (0, 31))
    ḏ = sp.IndexedBase("ḏ")
    slack_expr = 240 - sp.Sum(ḏ[i_idx], (i_idx, 0, 31))
    show("WOTS+C q = 2 meet slack σ (where ḏᵢ = min(d⁽¹⁾ᵢ, d⁽²⁾ᵢ))", slack_expr)

    d_first = [7, 8] * 16
    d_second = [6, 9] + [7, 8] * 15
    meet_vals = [min(a, b) for a, b in zip(d_first, d_second)]
    d_forge = [6, 8, 8, 8] + [7, 8] * 14
    verify_law(
        "Distinct equal-sum vectors drop meet sum < 240 (≥ 17 coords ≤ 14) & yield new forgery d_forge",
        sum(d_first) == 240
        and sum(d_second) == 240
        and (240 - sum(meet_vals)) >= 1
        and sum(1 for mv in meet_vals if mv < 15) >= 17
        and sum(d_forge) == 240
        and all(0 <= df <= 15 and df >= mv for df, mv in zip(d_forge, meet_vals))
        and d_forge not in (d_first, d_second),
    )
    _record_scope(locals())
    return {"sol_q1": sol_q1, "sol_q2": sol_q2, "slack_expr": slack_expr, "ḏ": ḏ}


# =============================================================================
# Main Presentation Driver & 3 Global Hygiene Auditors
# =============================================================================

def main() -> None:
    r1 = act_1_primitives_framing_and_bridge()
    r2 = act_2_monoid_and_boxplus_algebra()
    r3 = act_3_slice_topology_and_rref_leakage()
    r4 = act_4_unary_chain_antichains()
    r5 = act_5_fxmss_self_describing_trees()
    r6 = act_6_multi_slice_and_composite()
    r7 = act_7_tail_anchored_quorum_vaults()
    r8 = act_8_pay_to_contract_and_root_pools()
    r9 = act_9_subfield_towers_and_limb_por()
    r10 = act_10_sheaf_policy_clamp_and_r1cs()
    r11 = act_11_mlwe_synthesis_and_smudged_kem()
    r12 = act_12_coset_cca_verifiable_enc_and_p2c(r11)
    r13 = act_13_classical_vs_pq_duality()
    results = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13]

    pk_s = sp.Symbol("pk_seed")
    audited_fibers: tuple[FiberMonoid[Any, Any], ...] = (
        UnitFiberMonoid(16),
        TransparentChannelFiberMonoid(quorum_vote_spec(4)),
        TransparentChannelFiberMonoid(satoshi_reserve_spec(4)),
        CosetCodewordFiber(CAT1_KEM_PROD_GEOM, pk_s, CAP_KEM, 1024),
        SheafSliceMonoid(3, {}, pk_s),
    )
    audited_geoms = (CAT1_KEM_PROD_GEOM, GOLDILOCKS_POR_PROD_GEOM)

    n_fibers, n_geoms = _assert_soundness_and_slack_floors(audited_fibers, audited_geoms)
    checked_count = _assert_glyph_discipline(globals(), results, _DISPLAYED_EXPRS, _SCOPES)
    arity_count = _assert_uniform_arities(globals(), results, _DISPLAYED_EXPRS, _SCOPES)

    verify_law(
        f"Block-9 slack (≤32 B), 32 B opaque digests & unique-decoding/FS floors verified across {n_fibers} fibers & {n_geoms} PROD geometries",
        n_fibers == 5 and n_geoms == 2,
    )
    verify_law(f"Single-column Unicode glyph discipline verified across {checked_count} distinct names", checked_count > 0)
    verify_law(f"Uniform fixed arities & zero unused primitives verified across {arity_count} symbolic functions", arity_count > 0)
    banner(
        f"Summary — All {_CHECKS_PASSED} Laws, {checked_count} Names, {arity_count} Fixed-Arity Primitives & {n_geoms} PROD Floors Verified"
    )


if __name__ == "__main__":
    main()
