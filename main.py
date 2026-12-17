import os
import sys

PEERS = {}
UNITS = {}


def layout(n):
    got = PEERS.get(n)
    if got is not None:
        return got
    peers = []
    for r in range(n):
        for c in range(n):
            ps = [r * n + k for k in range(n) if k != c]
            ps += [k * n + c for k in range(n) if k != r]
            peers.append(ps)
    units = [[r * n + k for k in range(n)] for r in range(n)]
    units += [[k * n + c for k in range(n)] for c in range(n)]
    PEERS[n] = (peers, units)
    return peers, units


def propagate(dom, peers, units, less, greater, queue):
    inq = bytearray(len(dom))
    for i in queue:
        inq[i] = 1
    while True:
        while queue:
            i = queue.pop()
            inq[i] = 0
            d = dom[i]
            if d == 0:
                return False
            if d & (d - 1) == 0:
                keep = ~d
                for p in peers[i]:
                    old = dom[p]
                    new = old & keep
                    if new != old:
                        if new == 0:
                            return False
                        dom[p] = new
                        if not inq[p]:
                            inq[p] = 1
                            queue.append(p)
            # i < j: j sits above the smallest value i can take
            low = (d & -d).bit_length()
            cut = ~((1 << low) - 1)
            for j in less[i]:
                old = dom[j]
                new = old & cut
                if new != old:
                    if new == 0:
                        return False
                    dom[j] = new
                    if not inq[j]:
                        inq[j] = 1
                        queue.append(j)
            # j < i: j sits below the largest value i can take
            high = d.bit_length()
            cut = (1 << (high - 1)) - 1
            for j in greater[i]:
                old = dom[j]
                new = old & cut
                if new != old:
                    if new == 0:
                        return False
                    dom[j] = new
                    if not inq[j]:
                        inq[j] = 1
                        queue.append(j)
        # hidden singles: a value with one home in a row or column goes there
        moved = False
        for unit in units:
            once = 0
            twice = 0
            placed = 0
            for i in unit:
                d = dom[i]
                twice |= once & d
                once |= d
                if d & (d - 1) == 0:
                    placed |= d
            hidden = once & ~twice & ~placed
            while hidden:
                bit = hidden & -hidden
                hidden ^= bit
                for i in unit:
                    if dom[i] & bit:
                        dom[i] = bit
                        if not inq[i]:
                            inq[i] = 1
                            queue.append(i)
                        moved = True
                        break
        if not moved:
            return True


def search(dom, peers, units, less, greater, degree):
    best = -1
    best_size = 99
    best_deg = -1
    for i, d in enumerate(dom):
        size = d.bit_count()
        if 1 < size < best_size or (size == best_size and degree[i] > best_deg):
            best = i
            best_size = size
            best_deg = degree[i]
            if size == 2 and degree[i] >= 4:
                break
    if best < 0:
        return dom
    d = dom[best]
    while d:
        bit = d & -d
        d ^= bit
        trial = dom[:]
        trial[best] = bit
        if propagate(trial, peers, units, less, greater, [best]):
            got = search(trial, peers, units, less, greater, degree)
            if got is not None:
                return got
    return None


def solve_batch(data):
    nums = list(map(int, data.split()))
    pos = 1
    out = bytearray()
    for _ in range(nums[0]):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        m = n * n
        grid = nums[pos:pos + m]
        pos += m
        less = [[] for _ in range(m)]
        greater = [[] for _ in range(m)]
        edges = []
        for _ in range(k):
            a = nums[pos] * n + nums[pos + 1]
            b = nums[pos + 2] * n + nums[pos + 3]
            pos += 4
            less[a].append(b)
            greater[b].append(a)
            edges.append((a, b))
        # chain bounds: a run of t inequalities forces values apart by t
        lo = [1] * m
        hi = [n] * m
        for _ in range(n):
            changed = False
            for a, b in edges:
                if lo[b] < lo[a] + 1:
                    lo[b] = lo[a] + 1
                    changed = True
                if hi[a] > hi[b] - 1:
                    hi[a] = hi[b] - 1
                    changed = True
            if not changed:
                break
        dom = [((1 << hi[i]) - 1) & ~((1 << (lo[i] - 1)) - 1) for i in range(m)]
        queue = list(range(m))
        for i, v in enumerate(grid):
            if v:
                dom[i] = 1 << (v - 1)
        peers, units = layout(n)
        degree = [len(less[i]) + len(greater[i]) for i in range(m)]
        propagate(dom, peers, units, less, greater, queue)
        dom = search(dom, peers, units, less, greater, degree)
        for r in range(n):
            base = r * n
            for c in range(n):
                out.append(48 + dom[base + c].bit_length())
                out.append(32 if c + 1 < n else 10)
    return bytes(out)


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    if os.path.isdir(in_dir):
        os.makedirs(out_dir, exist_ok=True)
        for name in os.listdir(in_dir):
            if name.endswith(".in"):
                with open(os.path.join(in_dir, name), "rb") as fh:
                    data = fh.read()
                with open(os.path.join(out_dir, name[:-3] + ".out"), "wb") as fh:
                    fh.write(solve_batch(data))
    else:
        sys.stdout.buffer.write(solve_batch(sys.stdin.buffer.read()))


main()
