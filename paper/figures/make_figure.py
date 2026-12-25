"""Draw the conversion circuit and the reach of one gate from W."""
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

NAVY, TEAL, RUST, GREY = '#1f3a5f', '#1b7f79', '#b5532a', '#8a94a3'
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 10.5,
                     'mathtext.fontset': 'dejavusans'})

fig, (left, right) = plt.subplots(
    1, 2, figsize=(9.4, 2.4), gridspec_kw={'width_ratios': [1.6, 1]})


def box(x, y, w, h, text, color, fill='white', size=10.5):
    left.add_patch(FancyBboxPatch((x, y), w, h, lw=1.3, ec=color, fc=fill,
                                  boxstyle='round,pad=0,rounding_size=0.07',
                                  zorder=3))
    left.text(x + w / 2, y + h / 2, text, ha='center', va='center',
              color=color, fontsize=size, zorder=4)


for y, name in zip((2, 1, 0), 'ABC'):
    left.plot([0.35, 9.65], [y, y], color=GREY, lw=1.2, zorder=1)
    left.text(0.2, y, name, ha='right', va='center', color=NAVY,
              fontsize=11, fontweight='bold')
box(1.0, 1.72, 0.9, 0.56, r'$U_n$', NAVY)
box(1.0, 0.72, 0.9, 0.56, r'$U_m$', NAVY)
left.plot([2.7, 2.7], [1, 2], color=RUST, lw=2, zorder=2)
left.plot([2.7, 2.7], [1, 2], 'o', color=RUST, ms=7, zorder=4)
box(4.0, 1.72, 1.0, 0.56, r'$R$', NAVY)
box(5.3, -0.36, 3.7, 1.72, '', TEAL, '#eef7f6')
for x in (6.5, 7.8):
    left.plot([x, x], [0, 1], color=RUST, lw=2, zorder=5)
    left.plot([x, x], [0, 1], 'o', color=RUST, ms=7, zorder=6)
for x in (5.5, 6.8, 8.1):
    for y in (1, 0):
        box(x, y - 0.22, 0.7, 0.44, r'$R$', NAVY, size=9.5)
left.text(2.7, 2.52, 'one gate matches\nthe spectrum at A', ha='center',
          va='bottom', color=RUST)
left.text(7.15, 1.52, 'two gates move B and C', ha='center',
          va='bottom', color=TEAL)
left.text(0.35, -0.62, r'$x$', color=NAVY, fontsize=12, ha='center')
left.text(9.65, -0.62, r'$y$', color=NAVY, fontsize=12, ha='center')
left.text(5.0, -0.66, r'the word $AB,BC,BC$: works exactly when '
                      r'$r_A(y)^2\leq\Lambda(x)$',
          ha='center', va='center', color=NAVY, fontsize=9.5)
left.set(xlim=(-0.25, 10), ylim=(-0.85, 3.45))
left.axis('off')

right.plot([0, 1], [0, 0], color=GREY, lw=1.6, zorder=1)
right.plot([0, 5 / 9], [0, 0], color=TEAL, lw=9, alpha=0.45,
           solid_capstyle='butt', zorder=2)
for x, label, color in ((0, '0 ', GREY), (1 / 9, r'$W$: 1/9', NAVY),
                        (5 / 9, 'reach: 5/9', TEAL),
                        (1, r'$|000\rangle$: 1', NAVY)):
    right.plot([x, x], [-0.17, 0.17], color=color, lw=2, zorder=3)
    right.text(x + (0.04 if label.startswith('$W') else 0), -0.3, label,
               ha='center', va='top', color=color)
right.text(0.5, 0.36, 'squared radius at A\nafter one gate, starting from $W$',
           ha='center', va='bottom', color=NAVY)
right.set(xlim=(-0.06, 1.12), ylim=(-1.0, 1.15))
right.axis('off')

fig.subplots_adjust(left=0.01, right=0.99, top=0.99, bottom=0.01,
                    wspace=0.04)
fig.savefig(Path(__file__).with_name('conversion.png'), dpi=300)
