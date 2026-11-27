import AesSboxSlp

/-!
# WitnessInvA28D4G186GD14: Kernel-Verified Inverse AES S-Box SLP (A=28, AD=4, G=186, GD=14)

New directory-wide minimum gate depth (GD=14 < 15) at A=28 across all 103 inverse AES S-box circuits
in NIST usnistgov/Circuits@12030e3 (neither AD=4 nor AD=5 had GD=14; strictly dominates 4 NIST circuits
including aes-invsbox-a28-ad4-g202-gd15 by -16 gates and -1 depth).

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`        = 28
- `AND depth (AD)`  = 4
- `#Gates (G)`      = 186 (28 AND + 122 XOR + 36 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 14
- `256/256` exact agreement with FIPS-197 (`aesInvSboxLut` and algebraic `GF(2^8)` `aesInvSboxAlg`).
-/

namespace WitnessInvA28D4G186GD14

open AesSboxMc AesSboxSlp

def aesInvSbox_a28_ad4_g186_gd14 : SlpCircuit where
  gates := [
    ⟨.xor ,   4,   5⟩, -- w8: t1
    ⟨.xor ,   1,   7⟩, -- w9: t2
    ⟨.xor ,   0,   1⟩, -- w10: t3
    ⟨.xnor,   0,   3⟩, -- w11: t4
    ⟨.xor ,   6,   7⟩, -- w12: t5
    ⟨.xor ,   2,  10⟩, -- w13: t6
    ⟨.xor ,   2,   4⟩, -- w14: t7
    ⟨.xnor,  11,   8⟩, -- w15: t8
    ⟨.xnor,   0,   9⟩, -- w16: t9
    ⟨.xor ,  12,   2⟩, -- w17: t10
    ⟨.xor ,   5,   9⟩, -- w18: t11
    ⟨.xor ,  15,  13⟩, -- w19: t12
    ⟨.xnor,   1,   4⟩, -- w20: t13
    ⟨.xor ,   2,   5⟩, -- w21: t14
    ⟨.xor ,   2,   7⟩, -- w22: t15
    ⟨.xor ,   0,   8⟩, -- w23: t16
    ⟨.xor ,  12,  11⟩, -- w24: t17
    ⟨.xor ,  19,  14⟩, -- w25: t18
    ⟨.xnor,   7,   8⟩, -- w26: t19
    ⟨.xor ,  14,  10⟩, -- w27: t20
    ⟨.xor ,  14,   7⟩, -- w28: t21
    ⟨.xor ,  13,   6⟩, -- w29: t22
    ⟨.xor ,  17,   3⟩, -- w30: t23
    ⟨.xor ,  18,  11⟩, -- w31: t24
    ⟨.xnor,  13,   3⟩, -- w32: t25
    ⟨.xnor,  15,  14⟩, -- w33: t26
    ⟨.xor ,  16,   8⟩, -- w34: t27
    ⟨.xnor,  25,  24⟩, -- w35: t28
    ⟨.xor ,  10,  24⟩, -- w36: t29
    ⟨.and ,  16,   6⟩, -- w37: a1
    ⟨.and ,   0,  20⟩, -- w38: a2
    ⟨.xor ,  38,  37⟩, -- w39: t30
    ⟨.xor ,  30,  39⟩, -- w40: t31
    ⟨.xor ,  24,  20⟩, -- w41: t32
    ⟨.and ,  17,  11⟩, -- w42: a3
    ⟨.and ,  22,  36⟩, -- w43: a4
    ⟨.and ,  24,  19⟩, -- w44: a5
    ⟨.xor ,  42,  44⟩, -- w45: t33
    ⟨.xor ,  45,  39⟩, -- w46: t34
    ⟨.xor ,  46,  23⟩, -- w47: t35
    ⟨.xor ,   0,  46⟩, -- w48: t36
    ⟨.xor ,  18,  46⟩, -- w49: t37
    ⟨.xor ,  19,  46⟩, -- w50: t38
    ⟨.xnor,  45,  40⟩, -- w51: t39
    ⟨.and ,  27,  26⟩, -- w52: a6
    ⟨.and ,  14,  31⟩, -- w53: a7
    ⟨.xor ,  42,  52⟩, -- w54: t40
    ⟨.and ,  41,  33⟩, -- w55: a8
    ⟨.xor ,  55,  43⟩, -- w56: t41
    ⟨.xor ,  56,  40⟩, -- w57: t42
    ⟨.xor ,  53,  43⟩, -- w58: t43
    ⟨.xor ,  21,  54⟩, -- w59: t44
    ⟨.xnor,  59,  58⟩, -- w60: t45
    ⟨.and ,  60,  57⟩, -- w61: a9
    ⟨.xnor,  16,  61⟩, -- w62: t46
    ⟨.xnor,  45,  56⟩, -- w63: t47
    ⟨.and ,  61,  63⟩, -- w64: a10
    ⟨.xor ,  49,  64⟩, -- w65: t48
    ⟨.xnor,  61,  63⟩, -- w66: t49
    ⟨.xor ,  61,  47⟩, -- w67: t50
    ⟨.xor ,  61,  50⟩, -- w68: t51
    ⟨.xor ,  64,  67⟩, -- w69: t52
    ⟨.xor ,  64,  68⟩, -- w70: t53
    ⟨.xor ,  48,  64⟩, -- w71: t54
    ⟨.xor ,  38,  44⟩, -- w72: t55
    ⟨.xor ,  55,  72⟩, -- w73: t56
    ⟨.xnor,  73,  16⟩, -- w74: t57
    ⟨.xor ,  18,  10⟩, -- w75: t58
    ⟨.xnor,  34,  12⟩, -- w76: t59
    ⟨.and ,  32,  34⟩, -- w77: a11
    ⟨.xor ,  37,  77⟩, -- w78: t60
    ⟨.xor ,  34,  24⟩, -- w79: t61
    ⟨.xor ,  79,  46⟩, -- w80: t62
    ⟨.xor ,  75,  54⟩, -- w81: t63
    ⟨.xor ,  58,  78⟩, -- w82: t64
    ⟨.xor ,  82,  57⟩, -- w83: t65
    ⟨.xor ,  59,  78⟩, -- w84: t66
    ⟨.xor ,  76,  61⟩, -- w85: t67
    ⟨.xnor,  82,  61⟩, -- w86: t68
    ⟨.and ,  51,  84⟩, -- w87: a12
    ⟨.xor ,  80,  64⟩, -- w88: t69
    ⟨.and ,  87,  63⟩, -- w89: a13
    ⟨.xor ,  13,  89⟩, -- w90: t70
    ⟨.xnor,  11,  89⟩, -- w91: t71
    ⟨.xor ,  29,  89⟩, -- w92: t72
    ⟨.xor ,  79,  89⟩, -- w93: t73
    ⟨.xor ,  35,  89⟩, -- w94: t74
    ⟨.xor ,  89,  85⟩, -- w95: t75
    ⟨.xnor,  16,  89⟩, -- w96: t76
    ⟨.xor ,  89,  62⟩, -- w97: t77
    ⟨.xor ,   9,  87⟩, -- w98: t78
    ⟨.xor ,  61,  87⟩, -- w99: t79
    ⟨.xor ,  61,  75⟩, -- w100: t80
    ⟨.xor ,  82,  87⟩, -- w101: t81
    ⟨.xor ,  98,  21⟩, -- w102: t82
    ⟨.xor ,  98,  30⟩, -- w103: t83
    ⟨.and ,  86,  66⟩, -- w104: a14
    ⟨.and ,  83, 101⟩, -- w105: a15
    ⟨.xor ,  82,  73⟩, -- w106: t84
    ⟨.xor , 106,  81⟩, -- w107: t85
    ⟨.xor , 107,  29⟩, -- w108: t86
    ⟨.xor ,  22,  99⟩, -- w109: t87
    ⟨.xor ,  21,  99⟩, -- w110: t88
    ⟨.xor ,  22,  98⟩, -- w111: t89
    ⟨.xnor,  91, 109⟩, -- w112: t90
    ⟨.xor , 105, 111⟩, -- w113: t91
    ⟨.xnor,  91,  99⟩, -- w114: t92
    ⟨.xor ,  88, 104⟩, -- w115: t93
    ⟨.xor ,  94, 104⟩, -- w116: t94
    ⟨.xor ,  12, 116⟩, -- w117: t95
    ⟨.xnor,  71, 104⟩, -- w118: t96
    ⟨.xnor,  69, 105⟩, -- w119: t97
    ⟨.xnor, 103, 105⟩, -- w120: t98
    ⟨.xor ,  70, 105⟩, -- w121: t99
    ⟨.xnor,  97, 105⟩, -- w122: t100
    ⟨.xor ,  65, 104⟩, -- w123: t101
    ⟨.xnor,  95, 105⟩, -- w124: t102
    ⟨.and , 122, 118⟩, -- w125: a16
    ⟨.and , 124, 115⟩, -- w126: a17
    ⟨.xor ,   8,  22⟩, -- w127: t103
    ⟨.xor ,  28,  99⟩, -- w128: t104
    ⟨.xor , 128,   1⟩, -- w129: t105
    ⟨.xor , 125, 129⟩, -- w130: t106
    ⟨.xnor, 104, 128⟩, -- w131: t107
    ⟨.xnor, 102, 105⟩, -- w132: t108
    ⟨.xor ,  96, 104⟩, -- w133: t109
    ⟨.xor ,  71,  90⟩, -- w134: t110
    ⟨.xnor,  71,  92⟩, -- w135: t111
    ⟨.xor ,  89, 100⟩, -- w136: t112
    ⟨.xor ,  93, 104⟩, -- w137: t113
    ⟨.xor ,  14, 119⟩, -- w138: t114
    ⟨.xor ,  15, 120⟩, -- w139: t115
    ⟨.xor , 104, 110⟩, -- w140: t116
    ⟨.xnor, 108, 118⟩, -- w141: t117
    ⟨.xnor,  74, 118⟩, -- w142: t118
    ⟨.xor , 124, 127⟩, -- w143: t119
    ⟨.xor , 131,  10⟩, -- w144: t120
    ⟨.xor ,   8, 121⟩, -- w145: t121
    ⟨.xor , 104, 107⟩, -- w146: t122
    ⟨.and , 133, 120⟩, -- w147: a18
    ⟨.xor , 147,  73⟩, -- w148: t123
    ⟨.and , 112, 135⟩, -- w149: a19
    ⟨.xor , 149, 145⟩, -- w150: t124
    ⟨.and , 116, 132⟩, -- w151: a20
    ⟨.and , 117, 139⟩, -- w152: a21
    ⟨.and , 114, 134⟩, -- w153: a22
    ⟨.xor , 152, 148⟩, -- w154: t125
    ⟨.xor , 154, 150⟩, -- w155: S2
    ⟨.and , 121, 131⟩, -- w156: a23
    ⟨.and , 137, 113⟩, -- w157: a24
    ⟨.xnor, 136, 105⟩, -- w158: t126
    ⟨.and , 158, 123⟩, -- w159: a25
    ⟨.xor , 141, 159⟩, -- w160: t127
    ⟨.xor , 147, 160⟩, -- w161: t128
    ⟨.and , 119, 140⟩, -- w162: a26
    ⟨.and , 138, 144⟩, -- w163: a27
    ⟨.xor , 162, 153⟩, -- w164: t129
    ⟨.xor , 157, 126⟩, -- w165: t130
    ⟨.xor , 148, 165⟩, -- w166: t131
    ⟨.xor , 126, 163⟩, -- w167: t132
    ⟨.xor , 125, 157⟩, -- w168: t133
    ⟨.xor , 156, 159⟩, -- w169: t134
    ⟨.xor , 169, 164⟩, -- w170: t135
    ⟨.xor , 145, 142⟩, -- w171: t136
    ⟨.xor , 125, 151⟩, -- w172: t137
    ⟨.xor , 169, 171⟩, -- w173: t138
    ⟨.xor , 173, 167⟩, -- w174: S7
    ⟨.xor , 161, 167⟩, -- w175: S3
    ⟨.xnor, 166, 170⟩, -- w176: S5
    ⟨.xor ,  71,  73⟩, -- w177: t139
    ⟨.xnor, 119, 146⟩, -- w178: t140
    ⟨.xnor,  25, 115⟩, -- w179: t141
    ⟨.xnor,  15,  20⟩, -- w180: t142
    ⟨.xor , 180, 177⟩, -- w181: t143
    ⟨.and , 143, 179⟩, -- w182: a28
    ⟨.xor , 181, 156⟩, -- w183: t144
    ⟨.xor , 152, 182⟩, -- w184: t145
    ⟨.xor , 177, 149⟩, -- w185: t146
    ⟨.xor , 178, 162⟩, -- w186: t147
    ⟨.xor , 185, 172⟩, -- w187: t148
    ⟨.xor , 187, 170⟩, -- w188: S4
    ⟨.xor , 168, 186⟩, -- w189: t149
    ⟨.xnor, 189, 184⟩, -- w190: S0
    ⟨.xor , 130, 184⟩, -- w191: S1
    ⟨.xor , 183, 168⟩, -- w192: t150
    ⟨.xor , 192, 167⟩ -- w193: S6
  ]
  outs := [190, 191, 155, 175, 188, 176, 193, 174]

theorem aesInvSbox_a28_ad4_g186_gd14_cert :
    IsAesInvSboxSlp aesInvSbox_a28_ad4_g186_gd14 28 4 186 14 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   eval_eq_aesInvSboxLut_of_evalAll256 aesInvSbox_a28_ad4_g186_gd14 (by decide +kernel)⟩

theorem aesInvSbox_a28_ad4_g186_gd14_cert_alg :
    ∀ x : BitVec 8, aesInvSbox_a28_ad4_g186_gd14.eval x = aesInvSboxAlg x :=
  aesInvSbox_a28_ad4_g186_gd14_cert.eq_alg

#print axioms aesInvSbox_a28_ad4_g186_gd14_cert

end WitnessInvA28D4G186GD14
